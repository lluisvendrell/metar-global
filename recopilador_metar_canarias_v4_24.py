#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
RECOPILADOR METAR CANARIAS v4.24 — FILTRADO GEOGRÁFICO

FASES:
  1) Descarga NOAA primero y guarda sus observaciones en SQLite.
  2) El visor ya puede iniciarse; Ogimet completa el histórico en segundo plano.
  3) Ogimet trabaja de más reciente a más antiguo, en tramos de hasta 12 h.
  4) Registra intervalos consultados correctamente y omite la cobertura histórica existente.
  5) Reconsulta siempre las últimas 3 h para recoger informes retrasados/corregidos.
  6) En modo continuo, NOAA se refresca cada 5 minutos mientras Ogimet trabaja.
  7) Por defecto funciona indefinidamente hasta Ctrl+C; --once espera a completar Ogimet.

IMPORTANTE:
- No se consulta la API individual de NOAA en esta versión.
- Se descartan de antemano los boletines NIL tanto en Ogimet como en NOAA
  para no acumular registros vacíos en SQLite ni en los CSV.
- Se calcula y guarda delta_temp_24h en todas las observaciones válidas.
- La caché contiene los METAR actuales disponibles, no un archivo histórico.
  Cada descarga se incorpora a SQLite y no elimina observaciones anteriores.
- metar conserva originales por fuente; metar_clean es la tabla consolidada para el visor.
- metar_clean publica viento en nudos, redondeado a un decimal como máximo; metar conserva precisión completa.
- station_catalog aporta nombre, coordenadas y país cuando OurAirports dispone de ellos.
"""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor, as_completed
import csv
import gzip
import io
import json
import logging
import math
import os
import re
import sqlite3
import sys
import time
import threading
from collections import defaultdict
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Optional
from urllib.parse import urlencode

import requests

# ---------------------------------------------------------------------------
# ⚙️ CONFIGURACIÓN GENERAL — modificar aquí si se desea otra prueba
# ---------------------------------------------------------------------------
OGIMET_URL = "https://www.ogimet.com/cgi-bin/getmetar"
OURAIRPORTS_URL = (
    "https://raw.githubusercontent.com/davidmegginson/ourairports-data/"
    "main/airports.csv"
)
NOAA_CACHE_URL = "https://aviationweather.gov/data/cache/metars.cache.csv.gz"

# Ámbito geográfico de Canarias (incluye las siete islas y La Graciosa).
# El catálogo de aeropuertos y todos los METAR se filtran por estas coordenadas.
CANARIAS_LAT_MIN, CANARIAS_LAT_MAX = 27.5, 29.5
CANARIAS_LON_MIN, CANARIAS_LON_MAX = -18.5, -13.0

CARPETA_DATOS = Path("metar_canarias")
DB_PATH = CARPETA_DATOS / "metar_canarias.sqlite3"
LOG_PATH = CARPETA_DATOS / "recopilador_metar_canarias.log"
ESTACIONES_REGIONALES = set()
USER_AGENT = "METAR-Collector/4.1 (personal research; contact: local-user)"
TIMEOUT_OGIMET = 240
TIMEOUT_NOAA = 90
MAX_CYCLE_SECONDS = 300
MAX_METARS_OGIMET = 200_000
OGIMET_CHUNK_HOURS = 12
OGIMET_RECENT_REFRESH_HOURS = 3  # Reconsulta breve para retrasos y correcciones.
NOAA_INTERVAL_SECONDS = 300
DEFAULT_RUN_MINUTES = 0  # 0 = ejecución continua hasta Ctrl+C
LATE_REPORT_MINUTES = 90


# ---------------------------------------------------------------------------
# 🚩 LOG Y BANDERAS VISIBLES
# ---------------------------------------------------------------------------
def configurar_log(verbose: bool = True) -> None:
    CARPETA_DATOS.mkdir(parents=True, exist_ok=True)
    handlers = [logging.FileHandler(LOG_PATH, encoding="utf-8")]
    if verbose:
        handlers.append(logging.StreamHandler(sys.stdout))
    logging.basicConfig(
        level=logging.INFO,
        format="%(asctime)s | %(levelname)s | %(message)s",
        datefmt="%Y-%m-%d %H:%M:%S",
        handlers=handlers,
        force=True,
    )


def bandera(texto: str) -> None:
    logging.info("🚩 %s", texto)


def cronometro_inicio() -> float:
    return time.perf_counter()


def mostrar_duracion(etiqueta: str, inicio: float) -> float:
    segundos = time.perf_counter() - inicio
    logging.info("⏱️ %s: %.2f s (%.2f min)", etiqueta, segundos, segundos / 60)
    return segundos


def ahora_utc() -> datetime:
    return datetime.now(timezone.utc)


def sello_archivo(dt: Optional[datetime] = None) -> str:
    return (dt or ahora_utc()).strftime("%Y%m%dT%H%M%SZ")


def crear_id_ciclo() -> str:
    return sello_archivo() + f"_{int(time.time() * 1000) % 1000:03d}"


def crear_directorios() -> None:
    CARPETA_DATOS.mkdir(parents=True, exist_ok=True)
    (CARPETA_DATOS / "ogimet_snapshots").mkdir(exist_ok=True)


# ---------------------------------------------------------------------------
# 🗃️ BASE SQLITE — una fila por estación y hora de observación
# ---------------------------------------------------------------------------

def _fecha_observacion_utc(valor):
    try:
        dt = datetime.fromisoformat(str(valor).replace("Z", "+00:00"))
        return dt.replace(tzinfo=timezone.utc) if dt.tzinfo is None else dt.astimezone(timezone.utc)
    except (TypeError, ValueError):
        return None


def _es_de_noche(dt_utc, latitud, longitud):
    """Determina día/noche en la estación; cálculo ejecutado solo por el recopilador."""
    if dt_utc is None or latitud is None or longitud is None:
        return False
    try:
        if dt_utc.tzinfo is None:
            dt_utc = dt_utc.replace(tzinfo=timezone.utc)
        else:
            dt_utc = dt_utc.astimezone(timezone.utc)
        lat = math.radians(float(latitud))
        lon = float(longitud)
        if not (-90 <= math.degrees(lat) <= 90 and -180 <= lon <= 180):
            return False
        anio, mes = dt_utc.year, dt_utc.month
        dia = dt_utc.day + (dt_utc.hour + dt_utc.minute / 60 + dt_utc.second / 3600) / 24
        if mes <= 2:
            anio -= 1
            mes += 12
        a = anio // 100
        b = 2 - a + a // 4
        jd = int(365.25 * (anio + 4716)) + int(30.6001 * (mes + 1)) + dia + b - 1524.5
        t = (jd - 2451545.0) / 36525.0
        l0 = (280.46646 + t * (36000.76983 + 0.0003032 * t)) % 360
        m = 357.52911 + t * (35999.05029 - 0.0001537 * t)
        excentricidad = 0.016708634 - t * (0.000042037 + 0.0000001267 * t)
        mr = math.radians(m)
        centro = (math.sin(mr) * (1.914602 - t * (0.004817 + 0.000014 * t))
                  + math.sin(2 * mr) * (0.019993 - 0.000101 * t)
                  + math.sin(3 * mr) * 0.000289)
        omega = 125.04 - 1934.136 * t
        lambda_sol = l0 + centro - 0.00569 - 0.00478 * math.sin(math.radians(omega))
        epsilon0 = 23 + (26 + (21.448 - t * (46.815 + t * (0.00059 - t * 0.001813))) / 60) / 60
        epsilon = epsilon0 + 0.00256 * math.cos(math.radians(omega))
        decl = math.asin(math.sin(math.radians(epsilon)) * math.sin(math.radians(lambda_sol)))
        y = math.tan(math.radians(epsilon) / 2) ** 2
        l0r = math.radians(l0)
        eqtime = 4 * math.degrees(
            y * math.sin(2 * l0r) - 2 * excentricidad * math.sin(mr)
            + 4 * excentricidad * y * math.sin(mr) * math.cos(2 * l0r)
            - 0.5 * y * y * math.sin(4 * l0r)
            - 1.25 * excentricidad * excentricidad * math.sin(2 * mr))
        minutos = dt_utc.hour * 60 + dt_utc.minute + dt_utc.second / 60
        ha = math.radians((minutos + eqtime + 4 * lon) / 4 - 180)
        seno = math.sin(lat) * math.sin(decl) + math.cos(lat) * math.cos(decl) * math.cos(ha)
        elevacion = math.degrees(math.asin(max(-1.0, min(1.0, seno))))
        return elevacion <= -0.833
    except (TypeError, ValueError, OverflowError):
        return False


def resolver_nombre_svg(variables: dict, obs_time, latitud=None, longitud=None) -> str:
    """Resuelve en el recopilador el nombre exacto del SVG que guardará SQLite."""
    grupos = [str(x).upper().strip() for x in (variables.get("phenomena") or [])]
    # Conservar el grupo completo (p. ej. FEW200 o SCT250) para poder
    # distinguir las capas altas; no truncarlo a sus tres primeras letras.
    nubes = [str(x).upper().strip() for x in (variables.get("clouds") or [])]
    codigo = str(variables.get("symbol_code") or "").upper().strip()
    noche = _es_de_noche(obs_time, latitud, longitud)

    # Precipitación engelante: intensidad débil usa el símbolo de llovizna.
    if any(x.startswith("-FZRA") for x in grupos): return "dz.svg"
    if any("FZRA" in x for x in grupos): return "ra.svg"
    if any("FZDZ" in x for x in grupos): return "dz.svg"
    if any("FZFG" in x for x in grupos): return "fg.svg"

    mapa = {
        "TSGR": "tsgr.svg", "TSSN": "tssn.svg", "TSRA": "tsra.svg",
        "TSRA_WEAK": "tsra_debil.svg",
        "TS": "ts.svg", "FC": "twister.svg", "SS": "sa.svg",
        "DS": "du.svg", "PO": "du.svg", "FZ": "unknown.svg",
        "UP": "up.svg", "UNKNOWN": "unknown.svg",
        "RASN": "rasn.svg", "SNRA": "rasn.svg", "GR": "gr.svg",
        "GS": "gr.svg", "PL": "sn.svg", "IC": "sn.svg", "SG": "sn.svg",
        "RA": "ra.svg", "PY": "ra.svg", "DZ": "dz.svg", "SN": "sn.svg",
        "SN_WEAK": "sn_debil.svg",
        "VA": "va.svg", "FU": "fu.svg", "HZ": "hz.svg", "FG": "fg.svg",
        "BR": "br.svg", "DU": "du.svg", "SA": "sa.svg",
    }
    # Excepción: lluvia débil con cielo cubierto o visibilidad vertical.
    # clasificar_symbol_code() agrupa aquí -RA, -SHRA y mezclas débiles como DZ.
    # OVC/VV debe estar presente en el mismo METAR para usar el símbolo combinado.
    if codigo == "DZ" and any(n.startswith(("OVC", "VV")) for n in nubes):
        return "dz_ovc.svg"

    # Lluvia débil con nubosidad máxima FEW/SCT: se admite una sola capa
    # o ambas, pero no debe existir ninguna capa BKN, OVC o VV.
    if (codigo == "DZ" and nubes
            and all(n.startswith(("FEW", "SCT")) for n in nubes)):
        return "dz_few.svg"

    # Un fenómeno presente identificado siempre prevalece sobre la nubosidad.
    if codigo in mapa:
        if codigo in {"RA", "PY"} and any(n.startswith(("FEW", "SCT")) for n in nubes):
            return "luna_ra.svg" if noche else "sol_ra.svg"
        return mapa[codigo]

    # La cobertura más extensa prevalece sobre las capas FEW/SCT, incluso
    # cuando estas últimas están a gran altura. VV sin fenómeno equivale
    # visualmente a cielo cubierto y utiliza ovc.svg.
    if codigo in {"OVC", "VV"} or any(n.startswith(("OVC", "VV")) for n in nubes):
        return "ovc.svg"
    if codigo == "BKN" or any(n.startswith("BKN") for n in nubes):
        return "bkn.svg"

    # Símbolo especial de nubes altas: todas las capas deben ser FEW/SCT
    # con altura conocida de 20.000 ft o superior (altura METAR en centenas
    # de pies). No se activa con capas BKN/OVC/VV ni con altura ///.
    if nubes:
        capas_few_sct = []
        for nube in nubes:
            m = re.match(r"^(FEW|SCT)(\d{3})(?:CB|TCU)?(?:/{1,3})?$", nube)
            if not m:
                capas_few_sct = []
                break
            capas_few_sct.append(int(m.group(2)) >= 200)
        if capas_few_sct and all(capas_few_sct):
            return "luna_few20.svg" if noche else "sol_few20.svg"

    if codigo == "SCT" or any(n.startswith("SCT") for n in nubes):
        return "luna_nubes.svg" if noche else "sol_nubes.svg"
    if codigo == "FEW" or any(n.startswith("FEW") for n in nubes):
        return "luna_nubes.svg" if noche else "sol_nubes.svg"
    if codigo in {"CLR", "VMC"}:
        return "luna.svg" if noche else "sol.svg"
    return "unknown.svg"


def abrir_db() -> sqlite3.Connection:
    crear_directorios()
    # WAL permite que el visor lea mientras el recopilador incorpora registros.
    # timeout/busy_timeout reducen errores SQLITE_BUSY si coinciden escrituras.
    con = sqlite3.connect(DB_PATH, timeout=60)
    con.execute("PRAGMA busy_timeout=60000")
    modo_journal = con.execute("PRAGMA journal_mode").fetchone()[0].lower()
    if modo_journal != "wal":
        con.execute("PRAGMA journal_mode=WAL")
    con.execute("PRAGMA synchronous=NORMAL")
    con.execute("""
        CREATE TABLE IF NOT EXISTS metar (
            icao TEXT NOT NULL, obs_time TEXT NOT NULL, source TEXT NOT NULL,
            downloaded_at TEXT NOT NULL, raw_metar TEXT NOT NULL,
            temp_c REAL, dewpoint_c REAL, qnh_hpa REAL, wind_dir_deg REAL,
            wind_speed_kt REAL, wind_gust_kt REAL, visibility_km REAL,
            is_nil INTEGER NOT NULL DEFAULT 0, is_valid_metar INTEGER NOT NULL DEFAULT 1,
            age_minutes REAL, is_late_report INTEGER NOT NULL DEFAULT 0,
            first_seen_at TEXT, last_seen_at TEXT, seen_count INTEGER NOT NULL DEFAULT 1,
            PRIMARY KEY (icao, obs_time, source)
        )
    """)
    # Migración defensiva: permite reabrir una DB creada por una ejecución parcial.
    columnas = {r[1] for r in con.execute("PRAGMA table_info(metar)")}
    for nombre, definicion in (("first_seen_at", "TEXT"), ("last_seen_at", "TEXT"),
                               ("seen_count", "INTEGER NOT NULL DEFAULT 1")):
        if nombre not in columnas:
            con.execute(f"ALTER TABLE metar ADD COLUMN {nombre} {definicion}")
    con.execute("CREATE INDEX IF NOT EXISTS idx_metar_obs_time ON metar(obs_time)")
    con.execute("CREATE INDEX IF NOT EXISTS idx_metar_source_obs ON metar(source, obs_time)")
    # Registro de intervalos Ogimet consultados correctamente.
    con.execute("""
        CREATE TABLE IF NOT EXISTS ogimet_coverage (
            coverage_id INTEGER PRIMARY KEY AUTOINCREMENT,
            start_utc TEXT NOT NULL,
            end_utc TEXT NOT NULL,
            completed_at TEXT NOT NULL,
            records_count INTEGER NOT NULL DEFAULT 0,
            raw_rows INTEGER NOT NULL DEFAULT 0
        )
    """)
    con.execute(
        "CREATE INDEX IF NOT EXISTS idx_ogimet_coverage_range "
        "ON ogimet_coverage(start_utc, end_utc)"
    )
    con.execute("""
        CREATE TABLE IF NOT EXISTS source_station (
            source TEXT NOT NULL, icao TEXT NOT NULL, last_seen TEXT NOT NULL,
            PRIMARY KEY (source, icao)
        )
    """)
    con.execute("""
        CREATE TABLE IF NOT EXISTS station_snapshot (
            snapshot_id TEXT NOT NULL, source TEXT NOT NULL, downloaded_at TEXT NOT NULL,
            icao TEXT NOT NULL, report_count INTEGER NOT NULL DEFAULT 0,
            latest_obs_time TEXT, PRIMARY KEY (snapshot_id, source, icao)
        )
    """)
    con.execute("""
        CREATE TABLE IF NOT EXISTS cycle_metrics (
            cycle_id TEXT PRIMARY KEY, source TEXT NOT NULL, started_at TEXT NOT NULL,
            finished_at TEXT NOT NULL, duration_seconds REAL NOT NULL,
            raw_rows INTEGER NOT NULL DEFAULT 0, valid_rows INTEGER NOT NULL DEFAULT 0,
            nil_rows INTEGER NOT NULL DEFAULT 0, stations INTEGER NOT NULL DEFAULT 0,
            inserted_rows INTEGER NOT NULL DEFAULT 0, duplicate_rows INTEGER NOT NULL DEFAULT 0,
            late_rows INTEGER NOT NULL DEFAULT 0, status TEXT NOT NULL, error_text TEXT
        )
    """)
    con.execute("""
        CREATE TABLE IF NOT EXISTS station_catalog (
            icao TEXT PRIMARY KEY, name TEXT, latitude REAL, longitude REAL,
            country TEXT, municipality TEXT, airport_type TEXT, updated_at TEXT
        )
    """)
    con.execute("""
        CREATE TABLE IF NOT EXISTS metar_clean (
            icao TEXT NOT NULL, obs_time TEXT NOT NULL, source TEXT NOT NULL,
            downloaded_at TEXT NOT NULL, raw_metar TEXT NOT NULL,
            temp_c REAL, dewpoint_c REAL, humidity_pct REAL, qnh_hpa REAL,
            wind_dir_deg REAL, wind_speed_kt REAL, wind_gust_kt REAL,
            visibility_km REAL, phenomena_json TEXT, clouds_json TEXT,
            weather_code TEXT, symbol_code TEXT, simbolo TEXT, station_name TEXT, latitude REAL, longitude REAL,
            country TEXT, municipality TEXT, delta_temp_24h REAL,
            PRIMARY KEY (icao, obs_time)
        )
    """)
    columnas_clean = {
        r[1] for r in con.execute("PRAGMA table_info(metar_clean)")
    }
    if "symbol_code" not in columnas_clean:
        con.execute("ALTER TABLE metar_clean ADD COLUMN symbol_code TEXT")
    if "simbolo" not in columnas_clean:
        con.execute("ALTER TABLE metar_clean ADD COLUMN simbolo TEXT")
    # Migración aditiva para bases creadas por versiones previas.
    for nombre, definicion in (
        ("phenomena_json", "TEXT"), ("clouds_json", "TEXT"),
        ("weather_code", "TEXT"), ("station_name", "TEXT"),
        ("latitude", "REAL"), ("longitude", "REAL"),
        ("country", "TEXT"), ("municipality", "TEXT"),
        ("delta_temp_24h", "REAL"),
    ):
        if nombre not in columnas_clean:
            con.execute(f"ALTER TABLE metar_clean ADD COLUMN {nombre} {definicion}")

    con.execute("CREATE INDEX IF NOT EXISTS idx_clean_obs_time ON metar_clean(obs_time)")
    con.execute("CREATE INDEX IF NOT EXISTS idx_clean_icao_obs ON metar_clean(icao, obs_time)")

    # Migración única: reclasifica informes históricos para separar FG/BR/HZ.
    # Se registra su ejecución para no volver a recorrer todo el histórico en cada ciclo.
    con.execute("""
        CREATE TABLE IF NOT EXISTS app_migrations (
            migration_id TEXT PRIMARY KEY,
            applied_at TEXT NOT NULL
        )
    """)
    migracion_fenomenos = "weather_symbols_priority_unknown_v2"
    ya_migrada = con.execute(
        "SELECT 1 FROM app_migrations WHERE migration_id=?",
        (migracion_fenomenos,),
    ).fetchone()
    parser_metar = globals().get("extraer_variables_metar")
    if not ya_migrada and callable(parser_metar):
        filas_historicas = con.execute(
            "SELECT icao, obs_time, raw_metar FROM metar_clean"
        ).fetchall()
        for icao, obs_time, raw_metar in filas_historicas:
            variables = parser_metar(raw_metar or "")
            con.execute(
                """UPDATE metar_clean
                   SET symbol_code=?, weather_code=?,
                       phenomena_json=?, clouds_json=?
                   WHERE icao=? AND obs_time=?""",
                (
                    variables["symbol_code"], variables["weather_code"],
                    json.dumps(variables["phenomena"], ensure_ascii=False),
                    json.dumps(variables["clouds"], ensure_ascii=False),
                    icao, obs_time,
                ),
            )
        con.execute(
            "INSERT INTO app_migrations(migration_id, applied_at) VALUES (?, ?)",
            (migracion_fenomenos, ahora_utc().isoformat()),
        )


    # Migra una sola vez el nombre exacto del SVG a la base de datos.
    migracion_svg = "resolved_svg_filename_v1"
    ya_migrada_svg = con.execute(
        "SELECT 1 FROM app_migrations WHERE migration_id=?", (migracion_svg,)
    ).fetchone()
    if not ya_migrada_svg:
        filas_svg = con.execute(
            "SELECT icao, obs_time, phenomena_json, clouds_json, symbol_code, latitude, longitude "
            "FROM metar_clean"
        ).fetchall()
        for icao, obs_time, phenomena_json, clouds_json, symbol_code, lat, lon in filas_svg:
            try:
                variables_svg = {
                    "phenomena": json.loads(phenomena_json or "[]"),
                    "clouds": json.loads(clouds_json or "[]"),
                    "symbol_code": symbol_code,
                }
            except (TypeError, ValueError):
                variables_svg = {"phenomena": [], "clouds": [], "symbol_code": symbol_code}
            fecha_svg = _fecha_observacion_utc(obs_time)
            nombre_svg = resolver_nombre_svg(variables_svg, fecha_svg, lat, lon)
            con.execute(
                "UPDATE metar_clean SET simbolo=? WHERE icao=? AND obs_time=?",
                (nombre_svg, icao, obs_time),
            )
        con.execute(
            "INSERT INTO app_migrations(migration_id, applied_at) VALUES (?, ?)",
            (migracion_svg, ahora_utc().isoformat()),
        )

    # Completa symbol_code y los campos derivados en filas antiguas sin
    # sobrescribir valores ya calculados por una versión más reciente.
    parser_metar = globals().get("extraer_variables_metar")
    if callable(parser_metar):
        pendientes = con.execute(
            "SELECT icao, obs_time, raw_metar FROM metar_clean "
            "WHERE symbol_code IS NULL OR phenomena_json IS NULL OR clouds_json IS NULL OR simbolo IS NULL"
        ).fetchall()
        for icao, obs_time, raw_metar in pendientes:
            variables = parser_metar(raw_metar or "")
            con.execute(
                """UPDATE metar_clean
                   SET symbol_code=COALESCE(symbol_code, ?),
                       phenomena_json=COALESCE(phenomena_json, ?),
                       clouds_json=COALESCE(clouds_json, ?),
                       weather_code=COALESCE(weather_code, ?)
                   WHERE icao=? AND obs_time=?""",
                (variables["symbol_code"],
                 json.dumps(variables["phenomena"], ensure_ascii=False),
                 json.dumps(variables["clouds"], ensure_ascii=False),
                 variables["weather_code"], icao, obs_time),
            )
    # Recalcula todos los nombres SVG con el catálogo corto vigente.
    # No requiere borrar la base de datos y corrige nombres antiguos como nuboso.svg.
    migracion_catalogo_svg = "short_svg_filenames_up_unknown_v3"
    ya_migrada_catalogo = con.execute(
        "SELECT 1 FROM app_migrations WHERE migration_id=?",
        (migracion_catalogo_svg,),
    ).fetchone()
    if not ya_migrada_catalogo:
        filas_catalogo = con.execute(
            "SELECT icao, obs_time, phenomena_json, clouds_json, symbol_code, latitude, longitude "
            "FROM metar_clean"
        ).fetchall()
        for icao, obs_time, phenomena_json, clouds_json, symbol_code, lat, lon in filas_catalogo:
            try:
                variables_catalogo = {
                    "phenomena": json.loads(phenomena_json or "[]"),
                    "clouds": json.loads(clouds_json or "[]"),
                    "symbol_code": symbol_code,
                }
            except (TypeError, ValueError):
                variables_catalogo = {
                    "phenomena": [], "clouds": [], "symbol_code": symbol_code
                }
            nombre_catalogo = resolver_nombre_svg(
                variables_catalogo, _fecha_observacion_utc(obs_time), lat, lon
            )
            con.execute(
                "UPDATE metar_clean SET simbolo=? WHERE icao=? AND obs_time=?",
                (nombre_catalogo, icao, obs_time),
            )
        con.execute(
            "INSERT INTO app_migrations(migration_id, applied_at) VALUES (?, ?)",
            (migracion_catalogo_svg, ahora_utc().isoformat()),
        )

    # Reinterpreta una sola vez los METAR históricos para distinguir UP de UNKNOWN.
    # UP es precipitación detectada de tipo desconocido y usa up.svg; UNKNOWN queda
    # reservado a códigos/fenómenos fuera del catálogo.
    migracion_up = "unknown_precipitation_up_symbol_v1"
    ya_migrada_up = con.execute(
        "SELECT 1 FROM app_migrations WHERE migration_id=?", (migracion_up,)
    ).fetchone()
    if not ya_migrada_up:
        filas_up = con.execute(
            "SELECT icao, obs_time, raw_metar, latitude, longitude FROM metar_clean"
        ).fetchall()
        parser_up = globals().get("extraer_variables_metar")
        if callable(parser_up):
            for icao, obs_time, raw_metar, lat, lon in filas_up:
                variables_up = parser_up(raw_metar or "")
                nombre_up = resolver_nombre_svg(
                    variables_up, _fecha_observacion_utc(obs_time), lat, lon
                )
                con.execute(
                    """UPDATE metar_clean SET symbol_code=?, weather_code=?,
                       phenomena_json=?, clouds_json=?, simbolo=?
                       WHERE icao=? AND obs_time=?""",
                    (variables_up["symbol_code"], variables_up["weather_code"],
                     json.dumps(variables_up["phenomena"], ensure_ascii=False),
                     json.dumps(variables_up["clouds"], ensure_ascii=False),
                     nombre_up, icao, obs_time),
                )
        con.execute(
            "INSERT INTO app_migrations(migration_id, applied_at) VALUES (?, ?)",
            (migracion_up, ahora_utc().isoformat()),
        )

    # Corrige los METAR históricos FZUP: UP es el fenómeno identificador
    # (precipitación de tipo desconocido); FZ es solo su descriptor.
    migracion_fzup = "fzup_unknown_precipitation_symbol_v1"
    ya_migrada_fzup = con.execute(
        "SELECT 1 FROM app_migrations WHERE migration_id=?", (migracion_fzup,)
    ).fetchone()
    parser_fzup = globals().get("extraer_variables_metar")
    if not ya_migrada_fzup and callable(parser_fzup):
        filas_fzup = con.execute(
            "SELECT icao, obs_time, raw_metar, latitude, longitude "
            "FROM metar_clean WHERE UPPER(raw_metar) LIKE '%FZUP%'"
        ).fetchall()
        for icao, obs_time, raw_metar, lat, lon in filas_fzup:
            variables_fzup = parser_fzup(raw_metar or "")
            nombre_fzup = resolver_nombre_svg(
                variables_fzup, _fecha_observacion_utc(obs_time), lat, lon
            )
            con.execute(
                "UPDATE metar_clean SET symbol_code=?, weather_code=?, "
                "phenomena_json=?, simbolo=? WHERE icao=? AND obs_time=?",
                (variables_fzup["symbol_code"], variables_fzup["weather_code"],
                 json.dumps(variables_fzup["phenomena"], ensure_ascii=False),
                 nombre_fzup, icao, obs_time),
            )
        con.execute(
            "INSERT INTO app_migrations(migration_id, applied_at) VALUES (?, ?)",
            (migracion_fzup, ahora_utc().isoformat()),
        )

    # MM es un marcador de dato meteorológico ausente, no un fenómeno presente.
    # Reprocesa una sola vez las filas históricas que la versión anterior clasificó
    # erróneamente como UNKNOWN por interpretar MM como grupo de tiempo presente.
    migracion_mm_no_fenomeno = "metar_mm_missing_value_not_weather_v1"
    ya_migrada_mm = con.execute(
        "SELECT 1 FROM app_migrations WHERE migration_id=?",
        (migracion_mm_no_fenomeno,),
    ).fetchone()
    parser_mm = globals().get("extraer_variables_metar")
    if not ya_migrada_mm and callable(parser_mm):
        filas_mm = con.execute(
            "SELECT icao, obs_time, raw_metar, latitude, longitude "
            "FROM metar_clean WHERE UPPER(COALESCE(raw_metar,'')) LIKE '% MM %' "
            "AND (weather_code='UNKNOWN' OR phenomena_json LIKE '%MM%')"
        ).fetchall()
        for icao, obs_time, raw_metar, lat, lon in filas_mm:
            variables_mm = parser_mm(raw_metar or "")
            nombre_mm = resolver_nombre_svg(
                variables_mm, _fecha_observacion_utc(obs_time), lat, lon
            )
            con.execute(
                """UPDATE metar_clean SET symbol_code=?, weather_code=?,
                   phenomena_json=?, clouds_json=?, simbolo=?
                   WHERE icao=? AND obs_time=?""",
                (variables_mm["symbol_code"], variables_mm["weather_code"],
                 json.dumps(variables_mm["phenomena"], ensure_ascii=False),
                 json.dumps(variables_mm["clouds"], ensure_ascii=False),
                 nombre_mm, icao, obs_time),
            )
        con.execute(
            "INSERT INTO app_migrations(migration_id, applied_at) VALUES (?, ?)",
            (migracion_mm_no_fenomeno, ahora_utc().isoformat()),
        )
        logging.info(
            "🌤️ METAR históricos MM corregidos: %s filas (MM no es fenómeno)",
            len(filas_mm),
        )

    # Completa cualquier fila pendiente (incluidas filas previas sin metadatos de estación).
    pendientes_svg = con.execute(
        "SELECT icao, obs_time, phenomena_json, clouds_json, symbol_code, latitude, longitude "
        "FROM metar_clean WHERE simbolo IS NULL"
    ).fetchall()
    for icao, obs_time, phenomena_json, clouds_json, symbol_code, lat, lon in pendientes_svg:
        try:
            variables_svg = {"phenomena": json.loads(phenomena_json or "[]"),
                             "clouds": json.loads(clouds_json or "[]"),
                             "symbol_code": symbol_code}
        except (TypeError, ValueError):
            variables_svg = {"phenomena": [], "clouds": [], "symbol_code": symbol_code}
        nombre_svg = resolver_nombre_svg(variables_svg, _fecha_observacion_utc(obs_time), lat, lon)
        con.execute("UPDATE metar_clean SET simbolo=? WHERE icao=? AND obs_time=?",
                    (nombre_svg, icao, obs_time))
    # Corrige una sola vez el viento histórico publicado en MPS. Las tablas
    # almacenan la velocidad normalizada en nudos, igual que los informes KT.
    migracion_viento_mps = "normalize_metar_wind_mps_to_knots_v1"
    ya_migrada_viento = con.execute(
        "SELECT 1 FROM app_migrations WHERE migration_id=?",
        (migracion_viento_mps,),
    ).fetchone()
    parser_viento = globals().get("extraer_variables_metar")
    if not ya_migrada_viento and callable(parser_viento):
        filas_mps = con.execute(
            "SELECT icao, obs_time, source, raw_metar FROM metar "
            "WHERE upper(raw_metar) LIKE '%MPS%'"
        ).fetchall()
        for icao, obs_time, source, raw_metar in filas_mps:
            viento = parser_viento(raw_metar or "")
            con.execute(
                """UPDATE metar SET wind_dir_deg=?, wind_speed_kt=?, wind_gust_kt=?
                   WHERE icao=? AND obs_time=? AND source=?""",
                (viento["wind_dir_deg"], viento["wind_speed_kt"],
                 viento["wind_gust_kt"], icao, obs_time, source),
            )
        filas_mps_clean = con.execute(
            "SELECT icao, obs_time, raw_metar FROM metar_clean "
            "WHERE upper(raw_metar) LIKE '%MPS%'"
        ).fetchall()
        for icao, obs_time, raw_metar in filas_mps_clean:
            viento = parser_viento(raw_metar or "")
            con.execute(
                """UPDATE metar_clean SET wind_dir_deg=?, wind_speed_kt=?, wind_gust_kt=?
                   WHERE icao=? AND obs_time=?""",
                (viento["wind_dir_deg"], viento["wind_speed_kt"],
                 viento["wind_gust_kt"], icao, obs_time),
            )
        con.execute(
            "INSERT INTO app_migrations(migration_id, applied_at) VALUES (?, ?)",
            (migracion_viento_mps, ahora_utc().isoformat()),
        )
    # Migra ciclos iniciales completos de versiones anteriores. En v4.14 y
    # anteriores, el ciclo inicial consultaba por defecto una ventana de 60 h
    # y guardaba el resultado global en cycle_metrics. Solo se acepta status=OK.
    migracion_ogimet = "ogimet_coverage_from_legacy_initial_cycles_v1"
    ya_migrada_ogimet = con.execute(
        "SELECT 1 FROM app_migrations WHERE migration_id=?",
        (migracion_ogimet,),
    ).fetchone()
    if not ya_migrada_ogimet:
        ciclos = con.execute(
            """SELECT cycle_id, started_at
               FROM cycle_metrics
               WHERE source='OGIMET_INICIAL' AND status='OK'
               ORDER BY started_at"""
        ).fetchall()
        migrados = 0
        for cycle_id, started_txt in ciclos:
            try:
                fin_legado = datetime.fromisoformat(started_txt)
                if fin_legado.tzinfo is None:
                    fin_legado = fin_legado.replace(tzinfo=timezone.utc)
                else:
                    fin_legado = fin_legado.astimezone(timezone.utc)
                # La v4.14 fijaba el final de la ventana justo después de
                # started_at. Redondear al minuto evita reclamar segundos
                # adicionales que nunca se solicitaron.
                fin_legado = fin_legado.replace(second=0, microsecond=0)
                inicio_legado = fin_legado - timedelta(hours=60)
                existe = con.execute(
                    """SELECT 1 FROM ogimet_coverage
                       WHERE start_utc=? AND end_utc=? LIMIT 1""",
                    (inicio_legado.isoformat(), fin_legado.isoformat()),
                ).fetchone()
                if not existe:
                    con.execute(
                        """INSERT INTO ogimet_coverage
                           (start_utc, end_utc, completed_at, records_count, raw_rows)
                           VALUES (?, ?, ?, 0, 0)""",
                        (inicio_legado.isoformat(), fin_legado.isoformat(),
                         fin_legado.isoformat()),
                    )
                    migrados += 1
            except (TypeError, ValueError) as exc:
                logging.warning(
                    "⚠️ No se pudo migrar cobertura del ciclo Ogimet %s: %s",
                    cycle_id, exc
                )
        con.execute(
            "INSERT INTO app_migrations(migration_id, applied_at) VALUES (?, ?)",
            (migracion_ogimet, ahora_utc().isoformat()),
        )
        logging.info(
            "🧭 Migración de cobertura Ogimet: %s ciclos iniciales completos anteriores reconocidos",
            migrados,
        )

    # Normaliza una sola vez el viento ya publicado para el visor. Los datos
    # originales de la tabla metar no se redondean y conservan toda su precisión.
    migracion_viento_clean = "round_metar_clean_wind_to_1dp_v1"
    ya_migrado_viento_clean = con.execute(
        "SELECT 1 FROM app_migrations WHERE migration_id=?",
        (migracion_viento_clean,),
    ).fetchone()
    if not ya_migrado_viento_clean:
        con.execute("""UPDATE metar_clean
                       SET wind_speed_kt=ROUND(wind_speed_kt, 1)
                       WHERE wind_speed_kt IS NOT NULL""")
        con.execute("""UPDATE metar_clean
                       SET wind_gust_kt=ROUND(wind_gust_kt, 1)
                       WHERE wind_gust_kt IS NOT NULL""")
        con.execute(
            "INSERT INTO app_migrations(migration_id, applied_at) VALUES (?, ?)",
            (migracion_viento_clean, ahora_utc().isoformat()),
        )
        logging.info("🌬️ Viento de metar_clean normalizado a nudos y 1 decimal máximo")

    con.commit()
    return con


def extraer_tokens_observados(texto: str) -> list:
    """Devuelve solo los grupos anteriores a TEMPO/BECMG/RMK/etc."""
    tokens = texto.split()
    observados = []
    marcadores = {"TEMPO", "BECMG", "PROB30", "PROB40",
                  "RMK", "NOSIG", "INTER"}

    for token in tokens:
        limpio = token.strip("=,")
        if limpio in marcadores or re.fullmatch(r"FM\d{6}", limpio):
            break
        observados.append(limpio)

    return observados


def clasificar_symbol_code(phenomena: list, clouds: list,
                           tokens: list) -> str:
    """Elige un único símbolo según prioridad, conservando todos los grupos aparte."""
    originales = [str(x).upper().strip() for x in (phenomena or [])]
    grupos = [x.lstrip("+-") for x in originales]

    # Intensidades débiles: conservar el signo original para elegir el símbolo.
    if any(x.startswith("-TSRA") for x in originales):
        return "TSRA_WEAK"
    if any(x.startswith("-SHSN") or x.startswith("-SN") or x.startswith("-SG") or x.startswith("-SHSG") for x in originales):
        return "SN_WEAK"
    # Chubascos débiles de lluvia siguen el criterio visual de lluvia débil.
    if any(x.startswith("-SHRA") for x in originales):
        return "DZ"
    # Lluvia débil y mezclas lluvia/llovizna usan el símbolo de llovizna.
    if any(x.startswith("-RA") or "RADZ" in x or "DZRA" in x for x in originales):
        return "DZ"

    # 1) Combinaciones de tormenta: prevalecen sobre TS aislado y sobre el
    # fenómeno acompañante. Se admiten tanto grupos compuestos como separados.
    hay_ts = any(x.startswith("TS") for x in grupos)
    if any("TSGR" in x or "TSGS" in x for x in grupos) or (hay_ts and any("GR" in x or "GS" in x for x in grupos)):
        return "TSGR"
    if any("TSRA" in x for x in grupos) or (hay_ts and any("RA" in x or "DZ" in x for x in grupos)):
        return "TSRA"
    if any("TSSN" in x for x in grupos) or (hay_ts and any("SN" in x or "SG" in x for x in grupos)):
        return "TSSN"

    # 2) Fenómenos severos independientes.
    if any("FC" in x for x in grupos):
        return "FC"
    if any(x.startswith("TS") for x in grupos):
        return "TS"
    if any("SHGR" in x for x in grupos):
        return "GR"
    if any("SHSN" in x for x in grupos):
        return "SN"
    if any("SHRA" in x or x == "VCSH" for x in grupos):
        return "RA"
    if any("SQ" in x for x in grupos):
        return "SQ"

    # 3) Tormentas de polvo/arena y remolinos.
    if any("SS" in x for x in grupos):
        return "SS"
    if any("DS" in x for x in grupos):
        return "DS"
    if any("PO" in x for x in grupos):
        return "PO"

    # 4) Precipitación desconocida. En FZUP, FZ es un descriptor
    # de congelación y UP identifica el tipo de precipitación desconocido.
    # Debe prevalecer UP para usar up.svg, no el símbolo desconocido genérico.
    if any("UP" in x for x in grupos):
        return "UP"

    # 5) Engelante sin tipo de precipitación identificado.
    if any("FZ" in x for x in grupos):
        return "FZ"
    if any("RASN" in x or "SNRA" in x for x in grupos):
        return "RASN"
    if any("GR" in x or "GS" in x or "PL" in x or "IC" in x for x in grupos):
        return "GR"
    if any("RA" in x for x in grupos):
        return "RA"
    if any("DZ" in x for x in grupos):
        return "DZ"
    if any("SN" in x or "SG" in x for x in grupos):
        return "SN"
    if any("PY" in x for x in grupos):
        return "PY"
    # VCTS solo se representa como tormenta cuando no hay un fenómeno
    # observado en superficie que tenga un símbolo más específico.
    if any(x == "VCTS" for x in grupos):
        return "TS"

    # 6) Obscurecimientos: VA > FU > HZ > FG > BR > DU > SA.
    if any("VA" in x for x in grupos):
        return "VA"
    if any("FU" in x for x in grupos):
        return "FU"
    if any("HZ" in x for x in grupos):
        return "HZ"
    if any("FG" in x for x in grupos):
        return "FG"
    if any("BR" in x for x in grupos):
        return "BR"
    if any("DU" in x for x in grupos):
        return "DU"
    if any("SA" in x for x in grupos):
        return "SA"

    # Si hay un grupo meteorológico capturado pero ninguno de sus códigos
    # pertenece al catálogo conocido, activar el símbolo de diagnóstico.
    codigos_conocidos = (
        "VCTS", "VCSH", "MI", "PR", "BC", "DR", "BL", "SH", "TS", "FZ",
        "DZ", "RA", "SN", "SG", "IC", "PL", "GR", "GS", "UP", "BR", "FG",
        "FU", "VA", "DU", "SA", "HZ", "PY", "PO", "SQ", "FC", "SS", "DS",
    )
    if any(not any(codigo in grupo for codigo in codigos_conocidos) for grupo in grupos):
        return "UNKNOWN"

    # 7) Nubosidad/cielo: solo cuando no hay fenómeno presente.
    for grupo in ("OVC", "BKN", "SCT", "FEW", "VV"):
        if any(str(n).startswith(grupo) for n in (clouds or [])):
            return grupo
    upper_tokens = {str(t).upper() for t in (tokens or [])}
    if upper_tokens.intersection({"CAVOK", "SKC", "CLR", "NSC", "NCD"}):
        return "CLR"
    return "VMC"


def detectar_grupos_metar_desconocidos(tokens: list, grupos_conocidos: list) -> list:
    """Detecta posibles grupos de tiempo presente no soportados, sin confundir cabecera/estación."""
    conocidos = {str(x).upper() for x in (grupos_conocidos or [])}
    excluidos = {
        "METAR", "SPECI", "AUTO", "COR", "NIL", "CAVOK", "NSW",
        "NSC", "NCD", "SKC", "CLR", "NOSIG", "TEMPO", "BECMG", "MM",
        "RMK", "INTER", "PROB30", "PROB40", "VV",
    }
    # Empezar después del grupo de visibilidad reduce falsos positivos en ICAO y viento.
    inicio = None
    for i, token in enumerate(tokens or []):
        t = str(token).upper().strip("=,")
        if t == "CAVOK" or re.fullmatch(r"\d{4}", t) or re.fullmatch(r"\d+(?:\s+\d+/\d+|/\d+)?SM", t):
            inicio = i + 1
            break
    if inicio is None:
        return []

    desconocidos = []
    patron = re.compile(r"^(?:[-+])?(?:VC)?(?:MI|PR|BC|DR|BL|SH|TS|FZ)?[A-Z]{2,6}$")
    for token in (tokens or [])[inicio:]:
        t = str(token).upper().strip("=,")
        if (re.fullmatch(r"\d{2}/\d{2}|M\d{2}/M?\d{2}|Q\d{4}|A\d{4}", t)
                or re.fullmatch(r"(?:FEW|SCT|BKN|OVC|VV)(?:\d{3}|///)(?:CB|TCU)?", t)
                or re.fullmatch(r"(?:\d{3}|VRB)\d{2,3}(?:G\d{2,3})?(?:KT|MPS)", t)):
            break
        if t in excluidos or t in conocidos:
            continue
        if patron.fullmatch(t):
            limpio = t.lstrip("+-")
            if limpio not in conocidos and limpio not in excluidos:
                desconocidos.append(t)
    return list(dict.fromkeys(desconocidos))


def extraer_variables_metar(raw: str) -> dict:
    """Normaliza variables meteorológicas y grupos de tiempo/nubosidad."""
    texto = re.sub(r"\s+", " ", (raw or "").upper()).strip()
    out = {
        "temp_c": None, "dewpoint_c": None, "humidity_pct": None,
        "qnh_hpa": None, "wind_dir_deg": None, "wind_speed_kt": None,
        "wind_gust_kt": None, "visibility_km": None,
        "phenomena": [], "clouds": [], "weather_code": None, "symbol_code": None,
    }
    m = re.search(r"\b(M?\d{2})/(M?\d{2})\b", texto)
    if m:
        out["temp_c"] = float(m.group(1).replace("M", "-"))
        out["dewpoint_c"] = float(m.group(2).replace("M", "-"))
        import math
        t, td = out["temp_c"], out["dewpoint_c"]
        es = 6.112 * math.exp((17.67 * t) / (t + 243.5))
        e = 6.112 * math.exp((17.67 * td) / (td + 243.5))
        out["humidity_pct"] = round(max(0.0, min(100.0, 100.0 * e / es)), 1)

    m = re.search(r"\bQ(\d{4})\b", texto)
    if m:
        out["qnh_hpa"] = float(m.group(1))
    else:
        m = re.search(r"\bA(\d{4})\b", texto)
        if m:
            out["qnh_hpa"] = round(int(m.group(1)) * 0.338638866667, 2)

    # METAR de la mayoría de países usa KT; algunos, como Rusia, pueden
    # publicar el viento en MPS. La BD conserva siempre velocidades en nudos.
    m = re.search(
        r"\b(\d{3}|VRB)(\d{2,3})(?:G(\d{2,3}))?(KT|MPS)\b",
        texto,
    )
    if m:
        if m.group(1) != "VRB":
            out["wind_dir_deg"] = float(m.group(1))
        factor_a_nudos = 1.0 if m.group(4) == "KT" else 1.9438444924406
        out["wind_speed_kt"] = float(m.group(2)) * factor_a_nudos
        if m.group(3):
            out["wind_gust_kt"] = float(m.group(3)) * factor_a_nudos

    if re.search(r"\bCAVOK\b", texto):
        out["visibility_km"] = 10.0
    else:
        m = re.search(r"(?:^|\s)(9999|[0-9]{4})(?:\s|$)", texto)
        if m:
            vis_m = int(m.group(1))
            out["visibility_km"] = 10.0 if vis_m == 9999 else vis_m / 1000.0
        else:
            m = re.search(r"\b(\d+(?:\s+\d+/\d+|\d+/\d+)?)SM\b", texto)
            if m:
                try:
                    parts = m.group(1).split()
                    miles = float(parts[0])
                    if len(parts) > 1:
                        num, den = parts[1].split("/")
                        miles += float(num) / float(den)
                    elif "/" in parts[0]:
                        num, den = parts[0].split("/")
                        miles = float(num) / float(den)
                    out["visibility_km"] = round(miles * 1.609344, 2)
                except (ValueError, ZeroDivisionError):
                    pass

    tokens_observados = extraer_tokens_observados(texto)

    # Grupos de fenómeno: admite RASN, SHRASN, TSRA, -FZDZ y VCSH.
    wx_pattern = re.compile(
        r"^(?:[-+])?(?:VCTS|VCSH|TS|"
        r"(?:VC)?(?:MI|PR|BC|DR|BL|SH|TS|FZ)?"
        r"(?:DZ|RA|SN|SG|IC|PL|GR|GS|UP|BR|FG|FU|VA|DU|SA|HZ|"
        r"PY|PO|SQ|FC|SS|DS)+)$"
    )
    for token in tokens_observados:
        if wx_pattern.fullmatch(token):
            out["phenomena"].append(token)
    out["phenomena"] = list(dict.fromkeys(out["phenomena"]))
    grupos_desconocidos = detectar_grupos_metar_desconocidos(
        tokens_observados, out["phenomena"]
    )
    if grupos_desconocidos:
        out["phenomena"].extend(grupos_desconocidos)

    # FEW/SCT/BKN/OVC/VV con altura numérica o desconocida y CB/TCU.
    cloud_re = re.compile(
        r"^(FEW|SCT|BKN|OVC|VV)(?:[0-9]{3}|///)"
        r"(?:CB|TCU)?(?:/{1,3})?$"
    )
    for token in tokens_observados:
        if cloud_re.fullmatch(token):
            out["clouds"].append(token)
    out["clouds"] = list(dict.fromkeys(out["clouds"]))

    out["symbol_code"] = clasificar_symbol_code(
        out["phenomena"], out["clouds"], tokens_observados
    )

    codigo = out["symbol_code"]
    if codigo in {"TS", "TSRA", "TSRA_WEAK", "TSGR", "TSSN", "FC", "SQ", "SS", "DS", "PO"}:
        out["weather_code"] = "TS" if codigo in {"TS", "TSRA", "TSRA_WEAK", "TSGR", "TSSN"} else codigo
    elif codigo in {"SN", "SN_WEAK", "GR", "FZ", "RASN", "UP"}:
        out["weather_code"] = "SN" if codigo in {"SN", "SN_WEAK", "RASN"} else codigo
    elif codigo in {"RA", "DZ", "PY"}:
        out["weather_code"] = "RA"
    elif codigo in {"FG", "BR", "HZ", "DU", "SA", "FU", "VA"}:
        out["weather_code"] = codigo
    elif codigo in {"OVC", "BKN", "SCT", "FEW", "VV"}:
        out["weather_code"] = "CLOUD"
    elif codigo == "CLR":
        out["weather_code"] = "CLR"
    elif out["phenomena"]:
        out["weather_code"] = "UNKNOWN"
    return out


def viento_para_visor(valor):
    """Redondea una velocidad numérica a 0,1 kt sin alterar el dato original."""
    if valor is None:
        return None
    return round(float(valor) + 1e-10, 1)


def guardar_registro(con, icao, obs_time, source, raw_metar, downloaded_at=None):
    """Guarda solo estaciones del catálogo geográfico de Canarias."""
    if str(icao).strip().upper() not in ESTACIONES_REGIONALES:
        return False, False, {
            "is_nil": int(_es_metar_nil(raw_metar)), "is_valid_metar": 0,
            "age_minutes": 0, "is_late_report": 0,
        }
    if obs_time.tzinfo is None:
        obs_time = obs_time.replace(tzinfo=timezone.utc)
    obs_time = obs_time.astimezone(timezone.utc)
    downloaded_at = downloaded_at or ahora_utc()
    obs_iso, downloaded_iso = obs_time.isoformat(), downloaded_at.isoformat()
    variables = extraer_variables_metar(raw_metar)
    is_nil = int(_es_metar_nil(raw_metar))
    if is_nil:
        return False, False, {
            "is_nil": 1, "is_valid_metar": 0,
            "age_minutes": (downloaded_at - obs_time).total_seconds() / 60,
            "is_late_report": 0,
        }
    age_minutes = (downloaded_at - obs_time).total_seconds() / 60
    is_late = int(age_minutes > LATE_REPORT_MINUTES)
    exists = con.execute(
        "SELECT 1 FROM metar WHERE icao=? AND obs_time=? AND source=?",
        (icao, obs_iso, source)
    ).fetchone() is not None
    con.execute("""
        INSERT INTO metar (
            icao, obs_time, source, downloaded_at, raw_metar, temp_c, dewpoint_c,
            qnh_hpa, wind_dir_deg, wind_speed_kt, wind_gust_kt, visibility_km,
            is_nil, is_valid_metar, age_minutes, is_late_report,
            first_seen_at, last_seen_at, seen_count
        ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 1)
        ON CONFLICT(icao, obs_time, source) DO UPDATE SET
            downloaded_at=excluded.downloaded_at, raw_metar=excluded.raw_metar,
            temp_c=excluded.temp_c, dewpoint_c=excluded.dewpoint_c,
            qnh_hpa=excluded.qnh_hpa, wind_dir_deg=excluded.wind_dir_deg,
            wind_speed_kt=excluded.wind_speed_kt, wind_gust_kt=excluded.wind_gust_kt,
            visibility_km=excluded.visibility_km, is_nil=excluded.is_nil,
            is_valid_metar=excluded.is_valid_metar, age_minutes=excluded.age_minutes,
            is_late_report=excluded.is_late_report,
            last_seen_at=excluded.last_seen_at, seen_count=metar.seen_count+1
    """, (
        icao, obs_iso, source, downloaded_iso, raw_metar,
        variables["temp_c"], variables["dewpoint_c"], variables["qnh_hpa"],
        variables["wind_dir_deg"], variables["wind_speed_kt"],
        variables["wind_gust_kt"], variables["visibility_km"],
        is_nil, 1-is_nil, age_minutes, is_late, downloaded_iso, downloaded_iso
    ))

    if not is_nil:
        station = con.execute(
            "SELECT name, latitude, longitude, country, municipality FROM station_catalog WHERE icao=?",
            (icao,)
        ).fetchone() or (None, None, None, None, None)
        simbolo_svg = resolver_nombre_svg(variables, obs_time, station[1], station[2])
        # Para una misma observación, NOAA tiene preferencia operativa.
        # Las dos versiones originales permanecen en la tabla metar.
        con.execute("""
            INSERT INTO metar_clean (
                icao, obs_time, source, downloaded_at, raw_metar,
                temp_c, dewpoint_c, humidity_pct, qnh_hpa, wind_dir_deg,
                wind_speed_kt, wind_gust_kt, visibility_km, phenomena_json,
                clouds_json, weather_code, symbol_code, simbolo, station_name, latitude, longitude,
                country, municipality
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(icao, obs_time) DO UPDATE SET
                source=excluded.source, downloaded_at=excluded.downloaded_at,
                raw_metar=excluded.raw_metar, temp_c=excluded.temp_c,
                dewpoint_c=excluded.dewpoint_c, humidity_pct=excluded.humidity_pct,
                qnh_hpa=excluded.qnh_hpa, wind_dir_deg=excluded.wind_dir_deg,
                wind_speed_kt=excluded.wind_speed_kt, wind_gust_kt=excluded.wind_gust_kt,
                visibility_km=excluded.visibility_km, phenomena_json=excluded.phenomena_json,
                clouds_json=excluded.clouds_json, weather_code=excluded.weather_code,
                symbol_code=excluded.symbol_code, simbolo=excluded.simbolo,
                station_name=excluded.station_name, latitude=excluded.latitude,
                longitude=excluded.longitude, country=excluded.country,
                municipality=excluded.municipality
            WHERE excluded.source='NOAA' OR metar_clean.source!='NOAA'
        """, (
            icao, obs_iso, source, downloaded_iso, raw_metar,
            variables["temp_c"], variables["dewpoint_c"], variables["humidity_pct"],
            variables["qnh_hpa"], variables["wind_dir_deg"],
            viento_para_visor(variables["wind_speed_kt"]),
            viento_para_visor(variables["wind_gust_kt"]), variables["visibility_km"],
            json.dumps(variables["phenomena"], ensure_ascii=False),
            json.dumps(variables["clouds"], ensure_ascii=False),
            variables["weather_code"], variables["symbol_code"], simbolo_svg, *station
        ))
    return not exists, exists, {
        "is_nil": is_nil, "is_valid_metar": 1-is_nil,
        "age_minutes": age_minutes, "is_late_report": is_late
    }


def registrar_metricas(con, cycle_id, source, started, duration, raw_rows,
                       valid_rows, nil_rows, stations, inserted, duplicates,
                       late_rows, errors):
    finished = ahora_utc()
    con.execute("""
        INSERT OR REPLACE INTO cycle_metrics
        (cycle_id, source, started_at, finished_at, duration_seconds, raw_rows,
         valid_rows, nil_rows, stations, inserted_rows, duplicate_rows,
         late_rows, status, error_text)
        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
    """, (cycle_id, source, started.isoformat(), finished.isoformat(), duration,
          raw_rows, valid_rows, nil_rows, stations, inserted, duplicates,
          late_rows, "ERROR" if errors else "OK", " | ".join(errors) or None))
    con.commit()


def guardar_snapshot_estaciones(con, snapshot_id, source, downloaded_at, por_estacion):
    rows = [(snapshot_id, source, downloaded_at.isoformat(), icao,
             d["count"], d["latest"].isoformat() if d["latest"] else None)
            for icao, d in por_estacion.items()]
    if rows:
        con.executemany("""
            INSERT OR REPLACE INTO station_snapshot
            (snapshot_id, source, downloaded_at, icao, report_count, latest_obs_time)
            VALUES (?, ?, ?, ?, ?, ?)
        """, rows)
    con.execute("DELETE FROM source_station WHERE source=?", (source,))
    con.executemany(
        "INSERT INTO source_station(source, icao, last_seen) VALUES (?, ?, ?)",
        [(source, icao, downloaded_at.isoformat()) for icao in por_estacion])
    con.commit()


# ---------------------------------------------------------------------------
# ✈️ FASE 0 — CATÁLOGO DE AEROPUERTOS (OurAirports)
# ---------------------------------------------------------------------------
def cargar_catalogo_aeropuertos_local(con) -> int:
    """Usa el CSV local de OurAirports; solo lo descarga si todavía no existe."""
    bandera("FASE 0/3 — Catálogo OurAirports (caché local)")
    t0 = cronometro_inicio()
    CARPETA_DATOS.mkdir(parents=True, exist_ok=True)
    archivo_catalogo = CARPETA_DATOS / "ourairports_airports.csv"

    def csv_valido(ruta):
        try:
            with ruta.open("r", encoding="utf-8-sig", newline="") as f:
                columnas = {c.strip().lower() for c in next(csv.reader(f), [])}
            return {"ident", "type", "latitude_deg", "longitude_deg"}.issubset(columnas)
        except (OSError, UnicodeError, csv.Error):
            return False

    # Si el fichero esperado no existe, reutiliza cualquier CSV OurAirports válido
    # que ya esté en la carpeta de datos o en la carpeta de ejecución.
    if not archivo_catalogo.exists() or not csv_valido(archivo_catalogo):
        candidatos = []
        for carpeta in (CARPETA_DATOS, Path(".")):
            if carpeta.exists():
                candidatos.extend(sorted(carpeta.glob("*.csv")))
        encontrado = next(
            (p for p in candidatos if p != archivo_catalogo and csv_valido(p)),
            None
        )
        if encontrado is not None:
            archivo_catalogo = encontrado

    # Solo se accede a Internet si no hay ningún catálogo local utilizable.
    if not archivo_catalogo.exists() or not csv_valido(archivo_catalogo):
        logging.info("📥 No hay catálogo OurAirports local válido; descargando una copia inicial")
        try:
            respuesta = requests.get(
                OURAIRPORTS_URL, headers={"User-Agent": USER_AGENT}, timeout=60
            )
            respuesta.raise_for_status()
            contenido = respuesta.content
            cabecera = next(csv.reader(io.StringIO(
                contenido.decode("utf-8-sig", errors="replace")
            )), [])
            columnas = {c.strip().lower() for c in cabecera}
            requeridas = {"ident", "type", "latitude_deg", "longitude_deg"}
            if not requeridas.issubset(columnas):
                raise ValueError("El CSV descargado no contiene las columnas esperadas")
            temporal = archivo_catalogo.with_suffix(".csv.tmp")
            temporal.write_bytes(contenido)
            temporal.replace(archivo_catalogo)
            logging.info("💾 Catálogo OurAirports guardado en caché: %s", archivo_catalogo)
        except Exception as exc:
            existentes = con.execute("SELECT COUNT(*) FROM station_catalog").fetchone()[0]
            logging.exception("No se pudo descargar OurAirports; se conserva el catálogo SQLite")
            mostrar_duracion("Catálogo OurAirports (sin actualización)", t0)
            return existentes

    ahora = ahora_utc().isoformat()
    rows = []
    with archivo_catalogo.open("r", encoding="utf-8-sig", newline="") as f:
        for row in csv.DictReader(f):
            ident = (row.get("ident") or "").strip().upper()
            tipo = (row.get("type") or "").strip()
            if tipo not in {"large_airport", "medium_airport", "small_airport"}:
                continue
            if not re.fullmatch(r"[A-Z]{4}", ident):
                continue
            try:
                lat = float(row["latitude_deg"]) if row.get("latitude_deg") else None
                lon = float(row["longitude_deg"]) if row.get("longitude_deg") else None
            except (TypeError, ValueError):
                lat = lon = None
            if lat is None or lon is None:
                continue
            if not (CANARIAS_LAT_MIN <= lat <= CANARIAS_LAT_MAX
                    and CANARIAS_LON_MIN <= lon <= CANARIAS_LON_MAX):
                continue
            rows.append((
                ident, row.get("name") or None, lat, lon,
                row.get("iso_country") or None, row.get("municipality") or None,
                tipo, ahora
            ))

    if rows:
        con.executemany("""
            INSERT INTO station_catalog
            (icao, name, latitude, longitude, country, municipality, airport_type, updated_at)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(icao) DO UPDATE SET
                name=excluded.name, latitude=excluded.latitude,
                longitude=excluded.longitude, country=excluded.country,
                municipality=excluded.municipality, airport_type=excluded.airport_type,
                updated_at=excluded.updated_at
        """, rows)
        con.commit()

    global ESTACIONES_REGIONALES
    ESTACIONES_REGIONALES = {r[0] for r in con.execute(
        "SELECT icao FROM station_catalog WHERE latitude BETWEEN ? AND ? "
        "AND longitude BETWEEN ? AND ?",
        (CANARIAS_LAT_MIN, CANARIAS_LAT_MAX, CANARIAS_LON_MIN, CANARIAS_LON_MAX),
    ).fetchall()}
    logging.info("🏝️ Estaciones OACI dentro del ámbito de Canarias: %s", len(ESTACIONES_REGIONALES))
    logging.info("🏁 OurAirports: %s aeropuertos OACI leídos desde caché local (%s)",
                 f"{len(rows):,}", archivo_catalogo)
    mostrar_duracion("Lectura y guardado OurAirports local", t0)
    return len(rows)


# ---------------------------------------------------------------------------
# 🌍 FASE 1 — OGIMET GLOBAL, ÚLTIMAS 60 HORAS
# ---------------------------------------------------------------------------
_RE_METAR_NIL = re.compile(r"\bNIL\b", re.IGNORECASE)


def _es_metar_nil(raw: str) -> bool:
    return bool(_RE_METAR_NIL.search(raw or ""))


def parsear_ogimet(contenido: str):
    filas = list(csv.reader(io.StringIO(contenido)))
    if filas and filas[0]:
        cabecera = filas[0][0].strip().lower()
        if cabecera in {"icaoind", "station", "estacion"}:
            filas = filas[1:]

    descargado = ahora_utc()
    for fila in filas:
        if len(fila) < 7:
            continue
        icao = (fila[0] or "").strip().upper()
        if not re.fullmatch(r"[A-Z0-9]{4}", icao):
            continue
        try:
            dt = datetime(
                int(fila[1]), int(fila[2]), int(fila[3]),
                int(fila[4]), int(fila[5]), tzinfo=timezone.utc
            )
        except (ValueError, TypeError, IndexError):
            continue
        raw = ",".join(fila[6:]).strip()
        if _es_metar_nil(raw):
            continue
        upper = raw.upper()
        if not (upper.startswith("METAR ") or upper.startswith("SPECI ") or upper.startswith(icao + " ")):
            continue
        yield icao, dt, raw, descargado


def _restar_intervalos_cubiertos(inicio, fin, cubiertos):
    """Devuelve los huecos de [inicio, fin) que no cubren intervalos exitosos."""
    solapados = []
    for a, b in cubiertos:
        a, b = max(inicio, a), min(fin, b)
        if a < b:
            solapados.append((a, b))
    solapados.sort(key=lambda x: x[0])
    huecos, cursor = [], inicio
    for a, b in solapados:
        if a > cursor:
            huecos.append((cursor, a))
        cursor = max(cursor, b)
        if cursor >= fin:
            break
    if cursor < fin:
        huecos.append((cursor, fin))
    return huecos


def _dividir_huecos_recientes_primero(huecos, max_horas):
    """Divide huecos en bloques máximos y los ordena de más nuevo a más antiguo."""
    tramos = []
    max_delta = timedelta(hours=max_horas)
    for inicio, fin in huecos:
        cursor = fin
        while cursor > inicio:
            comienzo = max(inicio, cursor - max_delta)
            tramos.append((comienzo, cursor))
            cursor = comienzo
    return sorted(tramos, key=lambda tramo: tramo[1], reverse=True)


def descargar_ogimet_global(con, horas, tramo_horas=OGIMET_CHUNK_HOURS, etiqueta="inicial"):
    """Completa la ventana histórica sin repetir intervalos ya cubiertos.

    Las últimas OGIMET_RECENT_REFRESH_HOURS se reconsultan en cada ejecución
    para recoger METAR retrasados o corregidos. El resto solo se descarga si
    no existe cobertura exitosa registrada en ogimet_coverage.
    """
    cycle_id, started = crear_id_ciclo(), ahora_utc()
    t_total = cronometro_inicio()
    bandera(
        f"OGIMET {etiqueta.upper()}: completar últimas {horas:g}h; "
        f"tramos máximos de {tramo_horas}h; refresco reciente {OGIMET_RECENT_REFRESH_HOURS}h"
    )
    fin_global = ahora_utc().replace(second=0, microsecond=0)
    inicio_global = fin_global - timedelta(hours=horas)
    inicio_refresco = max(inicio_global, fin_global - timedelta(hours=OGIMET_RECENT_REFRESH_HOURS))

    filas = con.execute(
        "SELECT start_utc, end_utc FROM ogimet_coverage ORDER BY start_utc"
    ).fetchall()
    cubiertos = []
    for inicio_txt, fin_txt in filas:
        try:
            a = datetime.fromisoformat(inicio_txt)
            b = datetime.fromisoformat(fin_txt)
            a = a.replace(tzinfo=timezone.utc) if a.tzinfo is None else a.astimezone(timezone.utc)
            b = b.replace(tzinfo=timezone.utc) if b.tzinfo is None else b.astimezone(timezone.utc)
            if a < b:
                cubiertos.append((a, b))
        except (TypeError, ValueError):
            logging.warning("⚠️ Registro de cobertura Ogimet inválido: %r → %r", inicio_txt, fin_txt)

    huecos = _restar_intervalos_cubiertos(inicio_global, inicio_refresco, cubiertos)
    historicos = _dividir_huecos_recientes_primero(huecos, tramo_horas)
    # El refresco reciente siempre va primero; después, los huecos históricos
    # pendientes en orden cronológico inverso.
    ventanas = [(inicio_refresco, fin_global, True)] + [(a, b, False) for a, b in historicos]
    # Calcular la unión de los intervalos dentro de la ventana objetivo,
    # sin sumar varias veces las horas que aparecen en ciclos solapados.
    intervalos_en_ventana = sorted(
        (max(inicio_global, a), min(fin_global, b))
        for a, b in cubiertos
        if min(fin_global, b) > max(inicio_global, a)
    )
    horas_cubiertas = 0.0
    if intervalos_en_ventana:
        union_inicio, union_fin = intervalos_en_ventana[0]
        for a, b in intervalos_en_ventana[1:]:
            if a <= union_fin:
                union_fin = max(union_fin, b)
            else:
                horas_cubiertas += (union_fin - union_inicio).total_seconds() / 3600
                union_inicio, union_fin = a, b
        horas_cubiertas += (union_fin - union_inicio).total_seconds() / 3600
    logging.info("🕒 Ogimet UTC objetivo: %s → %s", inicio_global.isoformat(), fin_global.isoformat())
    logging.info(
        "🧭 Ogimet: refresco reciente=%sh; huecos históricos=%s; peticiones=%s; "
        "cobertura efectiva previa dentro de ventana=%.2fh",
        OGIMET_RECENT_REFRESH_HOURS, len(huecos), len(ventanas), horas_cubiertas
    )

    raw_path = (CARPETA_DATOS / "ogimet_global_60h_raw.csv" if etiqueta == "inicial"
                else CARPETA_DATOS / "ogimet_snapshots" / f"ogimet_{sello_archivo(started)}.csv")
    raw_all, raw_rows, valid_rows, nil_rows = [], 0, 0, 0
    inserted = duplicates = late_rows = total_bytes = 0
    por_estacion, errors = defaultdict(lambda: {"count": 0, "latest": None}), []
    for i, (begin, finish, es_refresco) in enumerate(ventanas, 1):
        params = {"begin": begin.strftime("%Y%m%d%H%M"),
                  "end": finish.strftime("%Y%m%d%H%M"), "lang": "eng", "header": "yes"}
        t_http = cronometro_inicio()
        try:
            response = requests.get(OGIMET_URL, params=params,
                                    headers={"User-Agent": USER_AGENT}, timeout=TIMEOUT_OGIMET)
            response.raise_for_status()
            content = response.content.decode("utf-8-sig", errors="replace")
            if not content.strip() or content.lstrip().lower().startswith(("sorry", "status: 501")):
                raise RuntimeError("respuesta vacía o mensaje de error de Ogimet")
            rows = list(csv.reader(io.StringIO(content)))
            raw_n = max(0, len(rows)-1)
            raw_rows += raw_n
            total_bytes += len(response.content)
            raw_all.extend(rows if i == 1 else rows[1:])
            t_parse = cronometro_inicio()
            tr_valid = tr_nil = tr_insert = tr_dup = tr_late = 0
            icaos_tramo = set()
            for icao, obs, raw, downloaded in parsear_ogimet(content):
                if icao not in ESTACIONES_REGIONALES:
                    continue
                if _es_metar_nil(raw):
                    tr_nil += 1
                    continue
                tr_valid += 1
                icaos_tramo.add(icao)
                d = por_estacion[icao]
                d["count"] += 1
                if d["latest"] is None or obs > d["latest"]:
                    d["latest"] = obs
                was_new, was_dup, flags = guardar_registro(
                    con, icao, obs, "OGIMET", raw, downloaded
                )
                tr_insert += int(was_new)
                tr_dup += int(was_dup)
                tr_late += flags["is_late_report"]

            # Un tramo que alcanza el límite podría estar truncado: no se marca cubierto.
            limitado = raw_n >= MAX_METARS_OGIMET
            if limitado:
                errors.append(f"tramo {i} alcanzó el límite de {MAX_METARS_OGIMET}")
                logging.warning("🚩 FLAG_OGIMET_LIMITE_FILAS tramo=%s", i)
            else:
                con.execute(
                    """INSERT INTO ogimet_coverage
                       (start_utc, end_utc, completed_at, records_count, raw_rows)
                       VALUES (?, ?, ?, ?, ?)""",
                    (begin.isoformat(), finish.isoformat(), ahora_utc().isoformat(), tr_valid, raw_n)
                )
            con.commit()
            valid_rows += tr_valid
            nil_rows += tr_nil
            inserted += tr_insert
            duplicates += tr_dup
            late_rows += tr_late
            tipo = "REFRESCO RECIENTE" if es_refresco else "HUECO HISTÓRICO"
            logging.info(
                "📥 Ogimet %s tramo %s/%s [%s]: %s → %s UTC",
                etiqueta, i, len(ventanas), tipo, begin.isoformat(), finish.isoformat()
            )
            logging.info("⏱️ Ogimet %s tramo %s/%s HTTP: %.2fs", etiqueta, i, len(ventanas),
                         time.perf_counter()-t_http)
            logging.info("⏱️ Ogimet %s tramo %s/%s parseo/SQLite: %.2fs", etiqueta, i, len(ventanas),
                         time.perf_counter()-t_parse)
            logging.info(
                "📦 Ogimet %s tramo %s/%s: brutas=%s informes=%s NIL=%s estaciones=%s "
                "nuevos=%s repetidos=%s cobertura=%s",
                etiqueta, i, len(ventanas), raw_n, tr_valid, tr_nil, len(icaos_tramo),
                tr_insert, tr_dup, "NO MARCADA (límite)" if limitado else "GUARDADA"
            )
        except Exception as exc:
            con.rollback()
            errors.append(f"tramo {i}: {exc}")
            logging.exception("🚩 FLAG_ERROR_OGIMET tramo %s/%s", i, len(ventanas))

    if raw_all:
        with raw_path.open("w", newline="", encoding="utf-8") as f:
            csv.writer(f).writerows(raw_all)
    downloaded_at = ahora_utc()
    guardar_snapshot_estaciones(con, cycle_id, "OGIMET", downloaded_at, por_estacion)
    duration = time.perf_counter()-t_total
    registrar_metricas(con, cycle_id, "OGIMET_"+etiqueta.upper(), started, duration,
                       raw_rows, valid_rows - nil_rows, nil_rows, len(por_estacion), inserted,
                       duplicates, late_rows, errors)
    logging.info("📊 OGIMET %s: brutas=%s informes=%s NIL=%s estaciones=%s nuevos=%s repetidos=%s retrasados=%s bytes=%s",
                 etiqueta.upper(), raw_rows, valid_rows, nil_rows, len(por_estacion),
                 inserted, duplicates, late_rows, total_bytes)
    if errors:
        logging.warning("🚩 FLAG_OGIMET_CON_ERRORES %s", " | ".join(errors))
    logging.info("⏱️ Ogimet total %s: %.2fs", etiqueta, duration)
    return {"cycle_id": cycle_id, "raw_rows": raw_rows, "records": valid_rows,
            "nil_rows": nil_rows, "stations": len(por_estacion), "inserted": inserted,
            "duplicates": duplicates, "late_rows": late_rows, "errors": errors,
            "requested_windows": len(ventanas), "skipped_covered_hours": max(
                0.0, horas - sum((b-a).total_seconds() for a, b, _ in ventanas) / 3600
            )}


# 🛰️ FASE 2 — NOAA: CACHÉ GLOBAL COMPLETA (SIN CONSULTAS API)
# ---------------------------------------------------------------------------
def parsear_fecha_noaa(valor, raw: str = "") -> Optional[datetime]:
    if valor not in (None, ""):
        s = str(valor).strip()
        try:
            if re.fullmatch(r"\d{9,13}(?:\.\d+)?", s):
                n = float(s)
                if n > 10**12:
                    n /= 1000.0
                return datetime.fromtimestamp(n, tz=timezone.utc)
            dt = datetime.fromisoformat(s.replace("Z", "+00:00"))
            return dt.replace(tzinfo=timezone.utc) if dt.tzinfo is None else dt.astimezone(timezone.utc)
        except (ValueError, OverflowError, OSError):
            pass

    m = re.search(r"\b(\d{2})(\d{2})(\d{2})Z\b", (raw or "").upper())
    if m:
        now = ahora_utc()
        day, hour, minute = map(int, m.groups())
        candidatos = []
        for delta_mes in (-1, 0, 1):
            mes = now.month + delta_mes
            anio = now.year
            if mes < 1:
                mes, anio = 12, anio - 1
            elif mes > 12:
                mes, anio = 1, anio + 1
            try:
                candidatos.append(datetime(anio, mes, day, hour, minute, tzinfo=timezone.utc))
            except ValueError:
                continue
        if candidatos:
            return min(candidatos, key=lambda d: abs((d - now).total_seconds()))
    return None


def extraer_campos_csv_noaa(row: dict):
    lower = {str(k).strip().lower(): v for k, v in row.items() if k is not None}
    icao = (lower.get("icaoid") or lower.get("station") or lower.get("station_id")
            or lower.get("stationid") or lower.get("id") or "")
    raw = (lower.get("rawob") or lower.get("raw_metar") or lower.get("raw")
           or lower.get("report") or lower.get("rawtext") or lower.get("raw_text") or "")
    icao = str(icao).strip().upper()
    raw = str(raw).strip()
    if not re.fullmatch(r"[A-Z0-9]{4}", icao) or not raw or _es_metar_nil(raw):
        return None
    dt = parsear_fecha_noaa(
        lower.get("obstime") or lower.get("obs_time") or lower.get("observation_time"), raw
    )
    if dt is None:
        return None
    return icao, dt, raw


def parsear_csv_noaa(contenido: str):
    lector = csv.DictReader(io.StringIO(contenido))
    for row in lector:
        parsed = extraer_campos_csv_noaa(row)
        if parsed:
            yield parsed


def descargar_noaa_cache(con):
    cycle_id, started = crear_id_ciclo(), ahora_utc()
    t_total = cronometro_inicio(); bandera("NOAA: CACHÉ GLOBAL COMPLETA")
    downloaded = None; errors = []
    t_http = cronometro_inicio()
    try:
        response = requests.get(NOAA_CACHE_URL,
            headers={"User-Agent": USER_AGENT, "Accept": "application/gzip, */*"},
            timeout=TIMEOUT_NOAA)
        response.raise_for_status()
        http_seconds = time.perf_counter() - t_http
        downloaded = ahora_utc()  # momento en que la caché completa ya está recibida
        t_parse = cronometro_inicio()
        content = gzip.decompress(response.content).decode("utf-8-sig", errors="replace")
        records = list(parsear_csv_noaa(content))
        logging.info("⏱️ NOAA HTTP/descarga: %.2fs | bytes comprimidos: %s", http_seconds, len(response.content))
        logging.info("⏱️ NOAA descompresión/parseo: %.2fs", time.perf_counter() - t_parse)
    except Exception as exc:
        errors.append(str(exc)); duration = time.perf_counter()-t_total
        logging.exception("🚩 FLAG_ERROR_NOAA")
        registrar_metricas(con, cycle_id, "NOAA", started, duration, 0, 0, 0, 0, 0, 0, 0, errors)
        return {"stations": 0, "errors": errors, "duration_seconds": duration}
    t_sqlite = cronometro_inicio()
    por_estacion = defaultdict(lambda: {"count": 0, "latest": None})
    inserted = duplicates = nils = late = 0
    for icao, obs, raw in records:
        if icao not in ESTACIONES_REGIONALES:
            continue
        if _es_metar_nil(raw):
            nils += 1
            continue
        d = por_estacion[icao]; d["count"] += 1
        if d["latest"] is None or obs > d["latest"]: d["latest"] = obs
        new, dup, flags = guardar_registro(con, icao, obs, "NOAA", raw, downloaded)
        inserted += int(new); duplicates += int(dup); late += flags["is_late_report"]
    con.commit()
    actualizar_variacion_temperatura_24h(con)
    guardar_snapshot_estaciones(con, cycle_id, "NOAA", downloaded, por_estacion)
    logging.info("⏱️ NOAA escritura SQLite/snapshot: %.2fs", time.perf_counter() - t_sqlite)
    duration = time.perf_counter()-t_total
    registrar_metricas(con, cycle_id, "NOAA", started, duration, len(records), len(records) - nils,
                       nils, len(por_estacion), inserted, duplicates, late, errors)
    logging.info("📊 NOAA: informes=%s estaciones=%s nuevos=%s repetidos=%s NIL=%s retrasados=%s",
                 len(records), len(por_estacion), inserted, duplicates, nils, late)
    logging.info("🚩 FLAGS NOAA NIL=%s RETRASADOS(>%smin)=%s DUPLICADOS=%s",
                 nils, LATE_REPORT_MINUTES, late, duplicates)
    logging.info("⏱️ NOAA ciclo completo: %.2fs", duration)
    return {"cycle_id": cycle_id, "stations": len(por_estacion), "records": len(records),
            "inserted": inserted, "duplicates": duplicates, "nil_rows": nils,
            "late_rows": late, "station_ids": set(por_estacion), "errors": errors,
            "duration_seconds": duration, "downloaded_at": downloaded}




def actualizar_variacion_temperatura_24h(con, horas_ventana: float = 72.0):
    """Calcula y guarda delta_temp_24h en todas las observaciones válidas de metar_clean.

    Para cada informe (icao, obs_time) con temperatura disponible dentro de la ventana
    reciente, busca la observación más cercana a exactamente 24 h antes con una
    tolerancia de ±60 minutos y guarda la diferencia (T_actual - T_24h_antes).
    """
    from bisect import bisect_left

    limite_sql = (ahora_utc() - timedelta(hours=float(horas_ventana))).isoformat()
    filas = con.execute(
        "SELECT icao, obs_time, temp_c, delta_temp_24h FROM metar_clean "
        "WHERE obs_time >= ? AND temp_c IS NOT NULL ORDER BY icao, obs_time",
        (limite_sql,),
    ).fetchall()

    por_estacion = defaultdict(list)
    for icao, obs_time, temp_c, delta_previo in filas:
        dt = _fecha_observacion_utc(obs_time)
        if dt is None:
            continue
        try:
            por_estacion[str(icao).upper()].append(
                (dt, float(temp_c), str(obs_time), delta_previo)
            )
        except (TypeError, ValueError):
            continue

    tolerancia_seg = 60 * 60
    actualizaciones = []
    estaciones_con_dato = 0

    for icao, observaciones in por_estacion.items():
        if len(observaciones) < 2:
            continue
        observaciones.sort(key=lambda r: r[0])
        tiempos = [r[0] for r in observaciones]
        estacion_actualizada = False

        for idx, (dt_act, temp_act, obs_iso, delta_previo) in enumerate(observaciones):
            objetivo = dt_act - timedelta(hours=24)
            pos = bisect_left(tiempos, objetivo)
            mejor_ref = None
            mejor_diff = tolerancia_seg + 1.0

            for cand_idx in (pos - 1, pos):
                if 0 <= cand_idx < idx:
                    cand = observaciones[cand_idx]
                    diff_seg = abs((cand[0] - objetivo).total_seconds())
                    if diff_seg <= tolerancia_seg and diff_seg < mejor_diff:
                        mejor_diff = diff_seg
                        mejor_ref = cand

            nuevo_delta = round(temp_act - mejor_ref[1], 1) if mejor_ref is not None else None
            if nuevo_delta is not None:
                estacion_actualizada = True

            if nuevo_delta != delta_previo:
                actualizaciones.append((nuevo_delta, icao, obs_iso))

        if estacion_actualizada:
            estaciones_con_dato += 1

    if actualizaciones:
        with con:
            con.executemany(
                "UPDATE metar_clean SET delta_temp_24h = ? WHERE icao = ? AND obs_time = ?",
                actualizaciones,
            )
    logging.info(
        "🌡️ Variación Temp 24h actualizada en metar_clean: %s filas modificadas (%s estaciones con referencia 24h)",
        len(actualizaciones),
        estaciones_con_dato,
    )


def exportar_resumen(con):
    bandera("EXPORTANDO INFORMES Y FLAGS")
    path = CARPETA_DATOS/"metar_consolidado.csv"
    cur=con.execute("""SELECT icao,obs_time,source,downloaded_at,raw_metar,temp_c,dewpoint_c,
        qnh_hpa,wind_dir_deg,wind_speed_kt,wind_gust_kt,visibility_km,is_nil,
        is_valid_metar,age_minutes,is_late_report,first_seen_at,last_seen_at,seen_count FROM metar ORDER BY icao,obs_time,source""")
    with path.open("w",newline="",encoding="utf-8-sig") as f:
        w=csv.writer(f);w.writerow([d[0] for d in cur.description]);w.writerows(cur)
    for table, filename in [("cycle_metrics","ciclos_resumen.csv"),("station_snapshot","estaciones_por_descarga.csv")]:
        cur=con.execute(f"SELECT * FROM {table}")
        with (CARPETA_DATOS/filename).open("w",newline="",encoding="utf-8-sig") as f:
            w=csv.writer(f);w.writerow([d[0] for d in cur.description]);w.writerows(cur)
    cur=con.execute("SELECT * FROM metar_clean ORDER BY icao, obs_time")
    with (CARPETA_DATOS/"metar_limpio.csv").open("w",newline="",encoding="utf-8-sig") as f:
        w=csv.writer(f);w.writerow([d[0] for d in cur.description]);w.writerows(cur)
    total,stations,nils,late=con.execute(
        "SELECT COUNT(*),COUNT(DISTINCT icao),SUM(is_nil),SUM(is_late_report) FROM metar").fetchone()
    logging.info("💾 CSV observaciones=%s ciclos=ciclos_resumen.csv snapshots=estaciones_por_descarga.csv",path)
    logging.info("🧮 BASE: filas=%s estaciones=%s NIL=%s retrasados=%s",total,stations,nils or 0,late or 0)


def _trabajo_ogimet_en_segundo_plano(horas, tramo_ogimet_horas):
    """Completa el histórico después de que NOAA haya dejado el visor operativo."""
    bandera("OGIMET: INICIO DE CARGA HISTÓRICA EN SEGUNDO PLANO")
    con = None
    try:
        # Cada hilo usa su propia conexión SQLite.
        con = abrir_db()
        resultado = descargar_ogimet_global(con, horas, tramo_ogimet_horas, "inicial")
        actualizar_variacion_temperatura_24h(con)
        exportar_resumen(con)
        logging.info(
            "🚀 HISTÓRICO OGIMET COMPLETADO: informes=%s; NOAA ya estaba disponible desde el inicio",
            resultado.get("records", 0),
        )
    except Exception:
        logging.exception("🚩 FLAG_ERROR_OGIMET_SEGUNDO_PLANO")
    finally:
        if con is not None:
            con.close()


def ejecutar_carga_inicial(horas=60, tramo_ogimet_horas=12):
    """Prepara catálogo y NOAA; devuelve el hilo que completa Ogimet en segundo plano."""
    bandera("INICIO RECOPILADOR METAR CANARIAS v4.24 — FILTRADO GEOGRÁFICO")
    logging.info("📁 Carpeta: %s", CARPETA_DATOS.resolve())
    logging.info(
        "⚙️ Prioridad: NOAA primero; después Ogimet %sh sin repetir cobertura, en tramos de hasta %sh; NOAA cada 5 min",
        horas, tramo_ogimet_horas,
    )

    con = abrir_db()
    try:
        # El catálogo local se carga antes de NOAA para enriquecer desde el inicio
        # las estaciones con nombre y coordenadas.
        try:
            cargar_catalogo_aeropuertos_local(con)
        except Exception:
            logging.exception("🚩 No se pudo actualizar OurAirports; se continúa con el catálogo SQLite")

        resultado_noaa = descargar_noaa_cache(con)
        if not resultado_noaa.get("errors"):
            bandera("🚀 NOAA DESCARGADO, DESCODIFICADO Y GUARDADO EN SQLITE: EL VISOR YA PUEDE INICIARSE")
        else:
            logging.warning("🚩 NOAA inicial terminó con errores; Ogimet continuará en segundo plano")
    finally:
        con.close()

    # Ogimet empieza solo después del commit NOAA y usa una conexión independiente.
    hilo_ogimet = threading.Thread(
        target=_trabajo_ogimet_en_segundo_plano,
        args=(horas, tramo_ogimet_horas),
        name="ogimet-historico",
        daemon=False,
    )
    hilo_ogimet.start()
    return hilo_ogimet


def bucle_programado(duracion_minutos=0, intervalo_noaa=300, tarea_ogimet=None):
    """Actualiza NOAA cada 5 min mientras Ogimet completa el histórico en otro hilo."""
    modo = "indefinida" if not duracion_minutos else f"{duracion_minutos} minutos"
    bandera(f"INICIO RECOPILADOR CONTINUO ({modo})")
    inicio = time.monotonic()
    fin = inicio + duracion_minutos * 60 if duracion_minutos else None
    siguiente_noaa = inicio + intervalo_noaa
    ciclo = 0
    while fin is None or time.monotonic() < fin:
        espera = max(0, siguiente_noaa - time.monotonic())
        if fin is not None:
            espera = min(espera, max(0, fin - time.monotonic()))
        if espera:
            time.sleep(espera)
        if fin is not None and time.monotonic() >= fin:
            break
        ciclo += 1
        bandera(f"CICLO {ciclo}: ACTUALIZACIÓN NOAA")
        con = abrir_db()
        try:
            try:
                descargar_noaa_cache(con)
            except Exception:
                logging.exception("🚩 FLAG_ERROR_CICLO_NOAA")
        finally:
            con.close()
        siguiente_noaa += intervalo_noaa
        while siguiente_noaa <= time.monotonic():
            siguiente_noaa += intervalo_noaa
    bandera("FIN RECOPILADOR CONTINUO")
    # No exportar ni cerrar el ciclo final mientras Ogimet siga escribiendo.
    if tarea_ogimet is not None and tarea_ogimet.is_alive():
        bandera("ESPERANDO A QUE OGIMET TERMINE PARA CERRAR EL RECOPILADOR")
        tarea_ogimet.join()
    con = abrir_db()
    try:
        exportar_resumen(con)
        integrity = con.execute("PRAGMA integrity_check").fetchone()[0]
        logging.info("🚩 FLAG_SQLITE_INTEGRITY=%s", integrity)
    finally:
        con.close()


def main():
    parser = argparse.ArgumentParser(
        description="Recopilador METAR de Canarias: NOAA prioritario + Ogimet incremental."
    )
    parser.add_argument("--hours", type=int, default=60,
                        help="Horas históricas iniciales de Ogimet (por defecto 60).")
    parser.add_argument("--interval", type=int, default=300,
                        help="Intervalo NOAA en segundos (por defecto 300).")
    parser.add_argument("--run-minutes", type=int, default=0,
                        help="Duración del bucle NOAA; 0 = indefinido hasta Ctrl+C.")
    parser.add_argument("--ogimet-chunk-hours", type=int, default=12,
                        help="Tamaño máximo de cada tramo pendiente de Ogimet (por defecto 12 h).")
    parser.add_argument("--once", action="store_true",
                        help="Realiza NOAA primero, completa Ogimet en segundo plano y termina al finalizar todo.")
    args = parser.parse_args()
    if not 1 <= args.hours <= 96:
        parser.error("--hours debe estar entre 1 y 96")
    if args.interval < 60:
        parser.error("--interval mínimo: 60 segundos")
    if not 1 <= args.ogimet_chunk_hours <= 24:
        parser.error("--ogimet-chunk-hours debe estar entre 1 y 24")
    if args.run_minutes < 0:
        parser.error("--run-minutes debe ser >=0")
    configurar_log()
    try:
        hilo_ogimet = ejecutar_carga_inicial(args.hours, args.ogimet_chunk_hours)
        if args.once:
            # --once conserva su significado: espera también a que termine el histórico.
            hilo_ogimet.join()
            con = abrir_db()
            try:
                integrity = con.execute("PRAGMA integrity_check").fetchone()[0]
                logging.info("🚩 FLAG_SQLITE_INTEGRITY=%s", integrity)
            finally:
                con.close()
        else:
            # En modo normal NOAA se refresca cada 5 min mientras Ogimet sigue en segundo plano.
            bucle_programado(args.run_minutes, args.interval, hilo_ogimet)
    except KeyboardInterrupt:
        logging.info("🛑 Parada solicitada (Ctrl+C)")
    except Exception:
        logging.exception("💥 Error fatal del recopilador")
        raise


if __name__=="__main__":
    main()
