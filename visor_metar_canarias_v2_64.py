"""VISOR METAR v2.50 — ÍNDICES SQLITE, BOUNDING BOX, CACHÉ SVG/GEOMETRÍAS Y PRE-CÁLCULO t±30/60m.

MAPA METEOROLÓGICO METAR MUNDIAL CON STREAMLIT Y PYDECK.

Este programa:
1. Descarga y guarda una base local de aeropuertos (OurAirports).
2. Lee los informes METAR exclusivamente desde metar_clean en SQLite; no descarga METAR de SQLite METAR.
3. Interpreta temperatura, humedad relativa, presión, visibilidad, viento, fecha y fenómeno meteorológico.
4. Descarga 60 horas de METAR y representa las últimas 36 horas en intervalos de 30 minutos.
5. Permite navegar por el tiempo, cambiar de variable, cambiar de país y alternar etiquetas desde el panel lateral o desde el HUD flotante.
6. Optimiza las interacciones: memoriza los contornos por país y solo construye la tabla de estaciones cuando se solicita.
7. Añade indicador de antigüedad del reporte (age badge), umbrales operativos rápidos y sparkline SVG de 24 h en la tarjeta (opción A).
"""

import base64
from concurrent.futures import ThreadPoolExecutor, as_completed
import hashlib
import html
import json
import threading
import tempfile
import pickle
import time
from urllib.parse import urlencode
import io
import csv
import difflib
import math
import os
from pathlib import Path
import re
import unicodedata
import sqlite3
from datetime import datetime, timezone, timedelta
import pandas as pd
import pydeck as pdk
import requests
import streamlit as st
import streamlit.components.v1 as components

# Configuración regional del visor METAR de Canarias.
CARPETA_DATOS_METAR = "metar_canarias"
RUTA_DB_METAR = os.path.join(CARPETA_DATOS_METAR, "metar_canarias.sqlite3")
CANARIAS_LAT_MIN, CANARIAS_LAT_MAX = 27.5, 29.5
CANARIAS_LON_MIN, CANARIAS_LON_MAX = -18.5, -13.0
CANARIAS_CENTRO_LAT, CANARIAS_CENTRO_LON = 28.3, -15.5
CANARIAS_ZOOM_INICIAL = 6.5


@st.cache_data(ttl=300, show_spinner=False)
def cargar_metadatos_radar_rainviewer():
    """Obtiene las imágenes de radar disponibles (RainViewer: últimas 2 h, pasos de 10 min)."""
    url = "https://api.rainviewer.com/public/weather-maps.json"
    respuesta = requests.get(url, timeout=12)
    respuesta.raise_for_status()
    datos = respuesta.json()
    frames = datos.get("radar", {}).get("past", [])
    host = datos.get("host")
    if not host or not frames:
        raise ValueError("RainViewer no ha devuelto imágenes de radar.")
    return host.rstrip("/"), frames


def crear_capas_radar_rainviewer(url_base_frame, lat_centro, lon_centro, zoom_mapa, url_frame_reserva=None):
    """Crea una cuadrícula 5x5 de teselas radar alrededor del centro visible.

    Se conserva el límite de zoom publicado por RainViewer para esta capa.
    La cuadrícula ampliada deja margen para desplazamientos y evita que el
    radar desaparezca al mover ligeramente el mapa sin provocar un rerun.
    """
    if not url_base_frame:
        ruta_transparente = os.path.join(
            tempfile.gettempdir(), "visor_metar_radar_transparente.png"
        )
        if not getattr(crear_capas_radar_rainviewer, "_png_listo", False):
            if not os.path.exists(ruta_transparente):
                png_transparente = base64.b64decode(
                    "iVBORw0KGgoAAAANSUhEUgAAAAEAAAABCAYAAAAfFcSJAAAADUlEQVQ4nGNgYGBgAAAABQABpfZFQAAAAABQABpfZFQAAAAABJRU5ErkJggg=="
                )
                with open(ruta_transparente, "wb") as archivo_png:
                    archivo_png.write(png_transparente)
            crear_capas_radar_rainviewer._png_listo = True
        imagen_tesela = ruta_transparente
        opacidad_tesela = 0
    else:
        imagen_tesela = None
        opacidad_tesela = 0.58

    zoom_radar = max(2, min(7, int(round(float(zoom_mapa)))))
    n = 2 ** zoom_radar

    lat_centro = max(-85.05112878, min(85.05112878, float(lat_centro)))
    lon_centro = ((float(lon_centro) + 180.0) % 360.0) - 180.0

    x_centro = int((lon_centro + 180.0) / 360.0 * n)
    lat_rad = math.radians(lat_centro)
    y_centro = int(
        (1.0 - math.asinh(math.tan(lat_rad)) / math.pi) / 2.0 * n
    )
    y_centro = max(0, min(n - 1, y_centro))

    capas = []
    for desplazamiento_x in range(-2, 3):
        x = (x_centro + desplazamiento_x) % n
        for desplazamiento_y in range(-2, 3):
            y = y_centro + desplazamiento_y
            if y < 0 or y >= n:
                continue

            oeste = x / n * 360.0 - 180.0
            este = (x + 1) / n * 360.0 - 180.0
            norte = math.degrees(
                math.atan(math.sinh(math.pi * (1.0 - 2.0 * y / n)))
            )
            sur = math.degrees(
                math.atan(math.sinh(math.pi * (1.0 - 2.0 * (y + 1) / n)))
            )
            url_tesela = (
                f"{url_base_frame}/512/{zoom_radar}/{x}/{y}/2/1_1.png"
                if url_base_frame else imagen_tesela
            )
            capas.append(
                pdk.Layer(
                    "BitmapLayer",
                    id=f"radar-rainviewer-{zoom_radar}-{x}-{y}",
                    data=None,
                    image=url_tesela,
                    bounds=[oeste, sur, este, norte],
                    opacity=opacidad_tesela,
                    pickable=False,
                )
            )
    return capas


@st.cache_data(ttl=86400, show_spinner=False)
def cargar_limites_paises_geojson():
    """Descarga una vez los límites administrativos mundiales de alta resolución (Natural Earth 1:10m)."""
    url = "https://raw.githubusercontent.com/nvkelso/natural-earth-vector/master/geojson/ne_10m_admin_0_countries.geojson"
    respuesta = requests.get(url, timeout=20)
    respuesta.raise_for_status()
    return respuesta.json()


@st.cache_data(show_spinner=False)
def cargar_contorno_pais(iso3):
    """Filtra y memoriza el GeoJSON de un país; evita recorrer el mundo en cada rerun."""
    if not iso3:
        return None
    geojson_mundo = cargar_limites_paises_geojson()
    features = [
        feature for feature in geojson_mundo.get("features", [])
        if (
            feature.get("properties", {}).get("ADM0_A3") == iso3
            or feature.get("properties", {}).get("ISO_A3") == iso3
            or feature.get("properties", {}).get("ISO3166-1-Alpha-3") == iso3
        )
    ]
    return {"type": "FeatureCollection", "features": features} if features else None


def crear_html_animacion_contorno(geojson_pais, lat_centro, lon_centro, zoom, nonce):
    """Crea un overlay SVG temporal para resaltar el país sin reconstruir las capas METAR."""
    geometries = [
        feature.get("geometry")
        for feature in (geojson_pais or {}).get("features", [])
        if feature.get("geometry")
    ]
    datos_geometrias = json.dumps(geometries, ensure_ascii=False, separators=(",", ":"))
    datos_nonce = json.dumps(str(nonce))
    return f"""<!doctype html>
<html><head><meta charset="utf-8"><style>
html,body{{margin:0;padding:0;width:1px;height:1px;overflow:hidden;background:transparent;}}
</style></head><body><script>
(function(){{
  const geometrias = {datos_geometrias};
  const centroLat = {float(lat_centro)};
  const centroLon = {float(lon_centro)};
  const zoomMapa = {float(zoom)};
  const nonce = {datos_nonce};
  const padre = window.parent;
  let intentos = 0;
  function mercator(lon, lat, escala) {{
    const limite = 85.05112878;
    lat = Math.max(-limite, Math.min(limite, lat));
    const rad = lat * Math.PI / 180;
    return {{
      x: (lon + 180) / 360 * escala,
      y: (1 - Math.log(Math.tan(rad) + 1 / Math.cos(rad)) / Math.PI) / 2 * escala
    }};
  }}
  function anilloPath(anillo, escala, centro, ancho, alto) {{
    if (!Array.isArray(anillo) || anillo.length < 2) return "";
    let anteriorX = null;
    const comandos = [];
    for (let i = 0; i < anillo.length; i++) {{
      const punto = anillo[i];
      if (!punto || punto.length < 2) continue;
      const proyectado = mercator(Number(punto[0]), Number(punto[1]), escala);
      let wx = proyectado.x;
      if (anteriorX !== null) {{
        while (wx - anteriorX > escala / 2) wx -= escala;
        while (wx - anteriorX < -escala / 2) wx += escala;
      }} else {{
        while (wx - centro.x > escala / 2) wx -= escala;
        while (wx - centro.x < -escala / 2) wx += escala;
      }}
      anteriorX = wx;
      const sx = (ancho / 2) + wx - centro.x;
      const sy = (alto / 2) + proyectado.y - centro.y;
      comandos.push((i === 0 ? "M" : "L") + sx.toFixed(1) + " " + sy.toFixed(1));
    }}
    return comandos.length ? comandos.join(" ") + " Z" : "";
  }}
  function geometriaPaths(geometria, escala, centro, ancho, alto) {{
    if (!geometria) return [];
    const paths = [];
    if (geometria.type === "Polygon") {{
      (geometria.coordinates || []).forEach(r => {{ const d = anilloPath(r, escala, centro, ancho, alto); if (d) paths.push(d); }});
    }} else if (geometria.type === "MultiPolygon") {{
      (geometria.coordinates || []).forEach(poly => poly.forEach(r => {{ const d = anilloPath(r, escala, centro, ancho, alto); if (d) paths.push(d); }}));
    }} else if (geometria.type === "GeometryCollection") {{
      (geometria.geometries || []).forEach(g => paths.push(...geometriaPaths(g, escala, centro, ancho, alto)));
    }}
    return paths;
  }}
  function dibujar() {{
    try {{
      const doc = padre.document;
      const chart = doc.querySelector('[data-testid="stDeckGlJsonChart"]') ||
                    doc.querySelector('[data-testid="stDeckGlJsonChart"] canvas')?.parentElement ||
                    doc.querySelector('canvas');
      if (!chart) {{
        if (++intentos < 30) setTimeout(dibujar, 100);
        return;
      }}
      const rect = chart.getBoundingClientRect();
      const ancho = rect.width, alto = rect.height;
      if (ancho < 10 || alto < 10) {{
        if (++intentos < 30) setTimeout(dibujar, 100);
        return;
      }}
      const escala = 512 * Math.pow(2, zoomMapa);
      const centro = mercator(centroLon, centroLat, escala);
      const paths = [];
      geometrias.forEach(g => paths.push(...geometriaPaths(g, escala, centro, ancho, alto)));
      if (!paths.length) return;
      const svgNS = "http://www.w3.org/2000/svg";
      const svg = doc.createElementNS(svgNS, "svg");
      svg.setAttribute("viewBox", `0 0 ${{ancho}} ${{alto}}`);
      svg.setAttribute("width", String(ancho));
      svg.setAttribute("height", String(alto));
      svg.setAttribute("aria-hidden", "true");
      Object.assign(svg.style, {{
        position: "fixed", left: rect.left + "px", top: rect.top + "px",
        width: ancho + "px", height: alto + "px", overflow: "hidden",
        pointerEvents: "none", zIndex: "999999"
      }});
      // El contorno es puramente decorativo: nunca debe interceptar clics
      // sobre controles del visor, aunque el navegador herede estilos SVG.
      svg.setAttribute("pointer-events", "none");
      svg.style.setProperty("pointer-events", "none", "important");
      paths.forEach(d => {{
        const halo = doc.createElementNS(svgNS, "path");
        halo.setAttribute("d", d);
        halo.setAttribute("fill", "none");
        halo.setAttribute("stroke", "#ff2929");
        halo.setAttribute("stroke-width", "5");
        halo.setAttribute("stroke-linejoin", "round");
        halo.setAttribute("stroke-linecap", "round");
        halo.setAttribute("class", "metar-contorno-halo");
        halo.setAttribute("pointer-events", "none");
        const linea = doc.createElementNS(svgNS, "path");
        linea.setAttribute("d", d);
        linea.setAttribute("fill", "none");
        linea.setAttribute("stroke", "#ff3434");
        linea.setAttribute("stroke-width", "2.1");
        linea.setAttribute("stroke-linejoin", "round");
        linea.setAttribute("stroke-linecap", "round");
        linea.setAttribute("class", "metar-contorno-linea");
        linea.setAttribute("pointer-events", "none");
        svg.appendChild(halo);
        svg.appendChild(linea);
      }});
      const estilo = doc.createElementNS(svgNS, "style");
      estilo.textContent = `
        @keyframes metarPulseFade {{
          0% {{opacity:0;}}
          10% {{opacity:.82;}}
          30% {{opacity:.22;}}
          48% {{opacity:.68;}}
          68% {{opacity:.14;}}
          100% {{opacity:0;}}
        }}
        .metar-contorno-halo {{stroke-width:4px;filter:drop-shadow(0 0 3px rgba(255,55,55,.55));opacity:.48;}}
        .metar-contorno-linea {{stroke-width:1.7px;filter:drop-shadow(0 0 2px rgba(255,55,55,.62));}}
        .metar-contorno-halo,.metar-contorno-linea {{animation:metarPulseFade 2450ms ease-in-out forwards;}}
      `;
      svg.insertBefore(estilo, svg.firstChild);
      const previo = doc.getElementById("metar-contorno-animado");
      if (previo) previo.remove();
      svg.id = "metar-contorno-animado";
      doc.body.appendChild(svg);
      setTimeout(() => {{ const actual = doc.getElementById("metar-contorno-animado"); if (actual === svg) svg.remove(); }}, 2650);
    }} catch (e) {{ console.warn("No se pudo dibujar el contorno animado del país:", e); }}
  }}
  dibujar();
}})();
</script></body></html>"""


def crear_html_animacion_estacion(lat_estacion, lon_estacion, nonce):
    """Dibuja un círculo rojo pulsante sobre la estación y lo elimina al terminar."""
    datos_nonce = json.dumps(str(nonce))
    return f"""<!doctype html>
<html><head><meta charset="utf-8"><style>
html,body{{margin:0;padding:0;width:1px;height:1px;overflow:hidden;background:transparent;}}
</style></head><body><script>
(function(){{
  const lat = {float(lat_estacion)};
  const lon = {float(lon_estacion)};
  const padre = window.parent;
  let intentos = 0;
  function mercator(lon, lat, escala) {{
    const limite = 85.05112878;
    lat = Math.max(-limite, Math.min(limite, lat));
    const rad = lat * Math.PI / 180;
    return {{
      x: (lon + 180) / 360 * escala,
      y: (1 - Math.log(Math.tan(rad) + 1 / Math.cos(rad)) / Math.PI) / 2 * escala
    }};
  }}
  function dibujar() {{
    try {{
      const doc = padre.document;
      const chart = doc.querySelector('[data-testid="stDeckGlJsonChart"]') ||
                    doc.querySelector('canvas')?.parentElement;
      if (!chart) {{ if (++intentos < 30) setTimeout(dibujar, 100); return; }}
      const rect = chart.getBoundingClientRect();
      if (rect.width < 10 || rect.height < 10) {{
        if (++intentos < 30) setTimeout(dibujar, 100);
        return;
      }}
      // El centrado del mapa se fija en la estación con zoom 8.5; el aro
      // se sitúa en el centro del viewport y deja visible el entorno.
      const x = rect.width / 2;
      const y = rect.height / 2;
      const ns = "http://www.w3.org/2000/svg";
      const svg = doc.createElementNS(ns, "svg");
      svg.setAttribute("viewBox", `0 0 ${{rect.width}} ${{rect.height}}`);
      Object.assign(svg.style, {{
        position:"fixed",left:rect.left+"px",top:rect.top+"px",
        width:rect.width+"px",height:rect.height+"px",
        pointerEvents:"none",zIndex:"1000000",overflow:"hidden"
      }});
      const estilo = doc.createElementNS(ns, "style");
      estilo.textContent = `
        @keyframes metarStationPulse {{
          0% {{ opacity:0; transform:scale(.35); }}
          12% {{ opacity:1; transform:scale(1); }}
          42% {{ opacity:.2; transform:scale(1.8); }}
          58% {{ opacity:.95; transform:scale(1); }}
          100% {{ opacity:0; transform:scale(2.2); }}
        }}
        .metar-station-ring {{
          fill:rgba(255,35,35,.12);stroke:#ff2525;stroke-width:3;
          transform-box:fill-box;transform-origin:center;
          filter:drop-shadow(0 0 5px rgba(255,0,0,.8));
          animation:metarStationPulse 2450ms ease-out forwards;
        }}
        .metar-station-core {{
          fill:#ff2525;stroke:#fff;stroke-width:1.5;
          filter:drop-shadow(0 0 5px rgba(255,0,0,.9));
          animation:metarStationPulse 2450ms ease-out forwards;
        }}`;
      svg.appendChild(estilo);
      const aro = doc.createElementNS(ns,"circle");
      aro.setAttribute("cx",x); aro.setAttribute("cy",y); aro.setAttribute("r","10");
      aro.setAttribute("class","metar-station-ring");
      const punto = doc.createElementNS(ns,"circle");
      punto.setAttribute("cx",x); punto.setAttribute("cy",y); punto.setAttribute("r","5");
      punto.setAttribute("class","metar-station-core");
      svg.appendChild(aro); svg.appendChild(punto);
      const previo = doc.getElementById("metar-estacion-animada");
      if (previo) previo.remove();
      svg.id = "metar-estacion-animada";
      doc.body.appendChild(svg);
      setTimeout(() => {{ if (svg.isConnected) svg.remove(); }}, 2650);
    }} catch(e) {{ console.warn("No se pudo dibujar el marcador de estación:",e); }}
  }}
  dibujar();
}})();
</script></body></html>"""


# Catálogo mundial completo de países y territorios (ISO 3166-1) sin dependencias externas.
# Formato: ISO2 -> (Nombre en español, ISO3, latitud, longitud, zoom)
CATALOGO_MUNDIAL_ISO2 = {
    "AF": ("Afganistán", "AFG", 33.9391, 67.7100, 5.2),
    "AL": ("Albania", "ALB", 41.1533, 20.1683, 7.0),
    "DE": ("Alemania", "DEU", 51.1657, 10.4515, 5.4),
    "AD": ("Andorra", "AND", 42.5462, 1.6016, 10.0),
    "AO": ("Angola", "AGO", -11.2027, 17.8739, 4.8),
    "AI": ("Anguila", "AIA", 18.2206, -63.0686, 10.0),
    "AQ": ("Antártida", "ATA", -75.2509, -0.0713, 2.5),
    "AG": ("Antigua y Barbuda", "ATG", 17.0608, -61.7964, 9.0),
    "SA": ("Arabia Saudí", "SAU", 23.8859, 45.0792, 4.5),
    "DZ": ("Argelia", "DZA", 28.0339, 1.6596, 4.5),
    "AR": ("Argentina", "ARG", -38.4161, -63.6167, 3.8),
    "AM": ("Armenia", "ARM", 40.0691, 45.0382, 7.0),
    "AW": ("Aruba", "ABW", 12.5211, -69.9683, 10.0),
    "AU": ("Australia", "AUS", -25.2744, 133.7751, 3.7),
    "AT": ("Austria", "AUT", 47.5162, 14.5501, 6.7),
    "AZ": ("Azerbaiyán", "AZE", 40.1431, 47.5769, 6.5),
    "BS": ("Bahamas", "BHS", 25.0343, -77.3963, 5.8),
    "BD": ("Bangladés", "BGD", 23.6850, 90.3563, 6.2),
    "BB": ("Barbados", "BRB", 13.1939, -59.5432, 9.5),
    "BH": ("Baréin", "BHR", 26.0667, 50.5577, 9.0),
    "BE": ("Bélgica", "BEL", 50.5039, 4.4699, 7.2),
    "BZ": ("Belice", "BLZ", 17.1899, -88.4976, 7.0),
    "BJ": ("Benín", "BEN", 9.3077, 2.3158, 6.0),
    "BM": ("Bermudas", "BMU", 32.3078, -64.7505, 10.0),
    "BY": ("Bielorrusia", "BLR", 53.7098, 27.9534, 5.8),
    "BO": ("Bolivia", "BOL", -16.2902, -63.5887, 4.8),
    "BQ": ("Bonaire, San Eustaquio y Saba", "BES", 12.1784, -68.2385, 8.5),
    "BA": ("Bosnia y Herzegovina", "BIH", 43.9159, 17.6791, 7.0),
    "BW": ("Botsuana", "BWA", -22.3285, 24.6849, 5.3),
    "BR": ("Brasil", "BRA", -14.2350, -51.9253, 3.6),
    "BN": ("Brunéi", "BRN", 4.5353, 114.7277, 8.0),
    "BG": ("Bulgaria", "BGR", 42.7339, 25.4858, 6.5),
    "BF": ("Burkina Faso", "BFA", 12.2383, -1.5616, 6.0),
    "BI": ("Burundi", "BDI", -3.3731, 29.9189, 7.5),
    "BT": ("Bután", "BTN", 27.5142, 90.4336, 7.5),
    "CV": ("Cabo Verde", "CPV", 16.5388, -23.0418, 7.0),
    "KH": ("Camboya", "KHM", 12.5657, 104.9910, 6.2),
    "CM": ("Camerún", "CMR", 7.3697, 12.3547, 5.4),
    "CA": ("Canadá", "CAN", 56.1304, -106.3468, 3.0),
    "QA": ("Catar", "QAT", 25.3548, 51.1839, 7.8),
    "TD": ("Chad", "TCD", 15.4542, 18.7322, 4.8),
    "CZ": ("Chequia", "CZE", 49.8175, 15.4730, 7.0),
    "CL": ("Chile", "CHL", -35.6751, -71.5430, 3.8),
    "CN": ("China", "CHN", 35.8617, 104.1954, 3.6),
    "CY": ("Chipre", "CYP", 35.1264, 33.4299, 7.0),
    "VA": ("Ciudad del Vaticano", "VAT", 41.9029, 12.4534, 12.0),
    "CO": ("Colombia", "COL", 4.5709, -74.2973, 5.0),
    "KM": ("Comoras", "COM", -11.6455, 43.3333, 8.0),
    "CG": ("Congo", "COG", -0.2280, 15.8277, 5.6),
    "KP": ("Corea del Norte", "PRK", 40.3399, 127.5101, 6.0),
    "KR": ("Corea del Sur", "KOR", 35.9078, 127.7669, 6.3),
    "CR": ("Costa Rica", "CRI", 9.7489, -83.7534, 7.0),
    "CI": ("Costa de Marfil", "CIV", 7.5400, -5.5471, 6.0),
    "HR": ("Croacia", "HRV", 45.1000, 15.2000, 6.8),
    "CU": ("Cuba", "CUB", 21.5218, -77.7812, 5.8),
    "CW": ("Curazao", "CUW", 12.1696, -68.9900, 9.5),
    "DK": ("Dinamarca", "DNK", 56.2639, 9.5018, 6.3),
    "DM": ("Dominica", "DMA", 15.4150, -61.3710, 9.0),
    "EC": ("Ecuador", "ECU", -1.8312, -78.1834, 6.0),
    "EG": ("Egipto", "EGY", 26.8206, 30.8025, 4.8),
    "SV": ("El Salvador", "SLV", 13.7942, -88.8965, 7.8),
    "AE": ("Emiratos Árabes Unidos", "ARE", 23.4241, 53.8478, 6.4),
    "ER": ("Eritrea", "ERI", 15.1794, 39.7823, 6.0),
    "SK": ("Eslovaquia", "SVK", 48.6690, 19.6990, 7.0),
    "SI": ("Eslovenia", "SVN", 46.1512, 14.9955, 7.5),
    "ES": ("España", "ESP", 40.4168, -3.7038, 5.5),
    "US": ("Estados Unidos", "USA", 39.8283, -98.5795, 3.4),
    "EE": ("Estonia", "EST", 58.5953, 25.0136, 7.0),
    "SZ": ("Esuatini", "SWZ", -26.5225, 31.4659, 8.0),
    "ET": ("Etiopía", "ETH", 9.1450, 40.4897, 5.0),
    "PH": ("Filipinas", "PHL", 12.8797, 121.7740, 5.0),
    "FI": ("Finlandia", "FIN", 61.9241, 25.7482, 5.5),
    "FJ": ("Fiyi", "FJI", -17.7134, 178.0650, 5.5),
    "FR": ("Francia", "FRA", 46.6033, 1.8883, 5.4),
    "GA": ("Gabón", "GAB", -0.8037, 11.6094, 6.2),
    "GM": ("Gambia", "GMB", 13.4432, -15.3101, 7.8),
    "GE": ("Georgia", "GEO", 42.3154, 43.3569, 6.0),
    "GH": ("Ghana", "GHA", 7.9465, -1.0232, 6.0),
    "GI": ("Gibraltar", "GIB", 36.1408, -5.3536, 11.0),
    "GD": ("Granada", "GRD", 12.1165, -61.6790, 9.5),
    "GR": ("Grecia", "GRC", 39.0742, 21.8243, 5.8),
    "GL": ("Groenlandia", "GRL", 71.7069, -42.6043, 3.0),
    "GP": ("Guadalupe", "GLP", 16.2650, -61.5510, 9.0),
    "GU": ("Guam", "GUM", 13.4443, 144.7937, 8.0),
    "GT": ("Guatemala", "GTM", 15.7835, -90.2308, 6.8),
    "GF": ("Guayana Francesa", "GUF", 3.9339, -53.1258, 6.5),
    "GG": ("Guernsey", "GGY", 49.4657, -2.5853, 10.0),
    "GN": ("Guinea", "GIN", 9.9456, -9.6966, 6.0),
    "GW": ("Guinea-Bisáu", "GNB", 11.8037, -15.1804, 7.2),
    "GQ": ("Guinea Ecuatorial", "GNQ", 1.6508, 10.2679, 7.2),
    "GY": ("Guyana", "GUY", 4.8604, -58.9302, 6.0),
    "HT": ("Haití", "HTI", 18.9712, -72.2852, 7.0),
    "HN": ("Honduras", "HND", 15.2000, -86.2419, 6.5),
    "HK": ("Hong Kong", "HKG", 22.3193, 114.1694, 9.5),
    "HU": ("Hungría", "HUN", 47.1625, 19.5033, 7.0),
    "IN": ("India", "IND", 20.5937, 78.9629, 4.0),
    "ID": ("Indonesia", "IDN", -0.7893, 113.9213, 4.0),
    "IQ": ("Irak", "IRQ", 33.2232, 43.6793, 5.4),
    "IR": ("Irán", "IRN", 32.4279, 53.6880, 4.6),
    "IE": ("Irlanda", "IRL", 53.1424, -7.6921, 6.5),
    "IM": ("Isla de Man", "IMN", 54.2361, -4.5481, 9.0),
    "CX": ("Isla de Navidad", "CXR", -10.4475, 105.6904, 9.5),
    "NF": ("Isla Norfolk", "NFK", -29.0408, 167.9547, 10.0),
    "IS": ("Islandia", "ISL", 64.9631, -19.0208, 5.0),
    "KY": ("Islas Caimán", "CYM", 19.3133, -81.2546, 8.5),
    "CC": ("Islas Cocos", "CCK", -12.1642, 96.8710, 9.5),
    "CK": ("Islas Cook", "COK", -21.2367, -159.7777, 5.5),
    "FO": ("Islas Feroe", "FRO", 61.8926, -6.9118, 7.5),
    "GS": ("Islas Georgias del Sur y Sandwich del Sur", "SGS", -54.4296, -36.5879, 6.5),
    "FK": ("Islas Malvinas", "FLK", -51.7963, -59.5236, 6.8),
    "MP": ("Islas Marianas del Norte", "MNP", 15.0979, 145.6739, 7.5),
    "MH": ("Islas Marshall", "MHL", 7.1315, 171.1845, 4.8),
    "PN": ("Islas Pitcairn", "PCN", -24.7036, -127.4393, 8.5),
    "SB": ("Islas Salomón", "SLB", -9.6457, 160.1562, 5.0),
    "TC": ("Islas Turcas y Caicos", "TCA", 21.6940, -71.7979, 8.0),
    "VG": ("Islas Vírgenes Británicas", "VGB", 18.4207, -64.6400, 9.0),
    "VI": ("Islas Vírgenes de los Estados Unidos", "VIR", 18.3358, -64.8963, 9.0),
    "IL": ("Israel", "ISR", 31.0461, 34.8516, 7.0),
    "IT": ("Italia", "ITA", 41.8719, 12.5674, 5.3),
    "JM": ("Jamaica", "JAM", 18.1096, -77.2975, 7.8),
    "JP": ("Japón", "JPN", 36.2048, 138.2529, 4.8),
    "JE": ("Jersey", "JEY", 49.2144, -2.1313, 10.0),
    "JO": ("Jordania", "JOR", 30.5852, 36.2384, 6.5),
    "KZ": ("Kazajistán", "KAZ", 48.0196, 66.9237, 4.0),
    "KE": ("Kenia", "KEN", -0.0236, 37.9062, 5.4),
    "KG": ("Kirguistán", "KGZ", 41.2044, 74.7661, 5.8),
    "KI": ("Kiribati", "KIR", 1.8709, -157.3630, 3.5),
    "XK": ("Kosovo", "XKX", 42.6026, 20.9030, 8.0),
    "KW": ("Kuwait", "KWT", 29.3117, 47.4818, 7.5),
    "LA": ("Laos", "LAO", 19.8563, 102.4955, 5.8),
    "LS": ("Lesoto", "LSO", -29.6100, 28.2336, 7.5),
    "LV": ("Letonia", "LVA", 56.8796, 24.6032, 7.0),
    "LB": ("Líbano", "LBN", 33.8547, 35.8623, 8.0),
    "LR": ("Liberia", "LBR", 6.4281, -9.4295, 6.5),
    "LY": ("Libia", "LBY", 26.3351, 17.2283, 4.5),
    "LI": ("Liechtenstein", "LIE", 47.1660, 9.5554, 9.5),
    "LT": ("Lituania", "LTU", 55.1694, 23.8813, 7.0),
    "LU": ("Luxemburgo", "LUX", 49.8153, 6.1296, 8.5),
    "MO": ("Macao", "MAC", 22.1987, 113.5439, 10.5),
    "MK": ("Macedonia del Norte", "MKD", 41.6086, 21.7453, 7.5),
    "MG": ("Madagascar", "MDG", -18.7669, 46.8691, 5.0),
    "MY": ("Malasia", "MYS", 4.2105, 101.9758, 5.2),
    "MW": ("Malaui", "MWI", -13.2543, 34.3015, 6.0),
    "MV": ("Maldivas", "MDV", 3.2028, 73.2207, 6.0),
    "ML": ("Malí", "MLI", 17.5707, -3.9962, 4.8),
    "MT": ("Malta", "MLT", 35.9375, 14.3754, 9.0),
    "MA": ("Marruecos", "MAR", 31.7917, -7.0926, 5.5),
    "MQ": ("Martinica", "MTQ", 14.6415, -61.0242, 9.0),
    "MU": ("Mauricio", "MUS", -20.3484, 57.5522, 8.5),
    "MR": ("Mauritania", "MRT", 21.0079, -10.9408, 4.8),
    "YT": ("Mayotte", "MYT", -12.8275, 45.1662, 9.5),
    "MX": ("México", "MEX", 23.6345, -102.5528, 4.3),
    "FM": ("Micronesia", "FSM", 6.8874, 158.2150, 4.8),
    "MD": ("Moldavia", "MDA", 47.4116, 28.3699, 7.0),
    "MC": ("Mónaco", "MCO", 43.7384, 7.4246, 11.5),
    "MN": ("Mongolia", "MNG", 46.8625, 103.8467, 4.3),
    "ME": ("Montenegro", "MNE", 42.7087, 19.3744, 8.0),
    "MS": ("Montserrat", "MSR", 16.7425, -62.1874, 10.0),
    "MZ": ("Mozambique", "MOZ", -18.6657, 35.5296, 4.8),
    "MM": ("Myanmar (Birmania)", "MMR", 21.9162, 95.9560, 5.0),
    "NA": ("Namibia", "NAM", -22.9576, 18.4904, 5.0),
    "NR": ("Nauru", "NRU", -0.5228, 166.9315, 9.0),
    "NP": ("Nepal", "NPL", 28.3949, 84.1240, 6.2),
    "NI": ("Nicaragua", "NIC", 12.8654, -85.2072, 6.5),
    "NE": ("Níger", "NER", 17.6078, 8.0817, 4.8),
    "NG": ("Nigeria", "NGA", 9.0820, 8.6753, 5.3),
    "NU": ("Niue", "NIU", -19.0544, -169.8672, 9.5),
    "NO": ("Noruega", "NOR", 60.4720, 8.4689, 5.0),
    "NC": ("Nueva Caledonia", "NCL", -20.9043, 165.6180, 5.5),
    "NZ": ("Nueva Zelanda", "NZL", -40.9006, 174.8860, 4.7),
    "OM": ("Omán", "OMN", 21.4735, 55.9754, 5.5),
    "NL": ("Países Bajos (Holanda)", "NLD", 52.1326, 5.2913, 7.0),
    "PK": ("Pakistán", "PAK", 30.3753, 69.3451, 4.8),
    "PW": ("Palaos", "PLW", 7.5150, 134.5825, 7.0),
    "PS": ("Palestina", "PSE", 31.9522, 35.2332, 8.0),
    "PA": ("Panamá", "PAN", 8.5380, -80.7821, 6.8),
    "PG": ("Papúa Nueva Guinea", "PNG", -6.3150, 143.9555, 5.0),
    "PY": ("Paraguay", "PRY", -23.4425, -58.4438, 5.6),
    "PE": ("Perú", "PER", -9.1900, -75.0152, 4.7),
    "PF": ("Polinesia Francesa", "PYF", -17.6797, -149.4068, 4.8),
    "PL": ("Polonia", "POL", 51.9194, 19.1451, 5.8),
    "PT": ("Portugal", "PRT", 39.3999, -8.2245, 6.2),
    "PR": ("Puerto Rico", "PRI", 18.2208, -66.5901, 8.0),
    "GB": ("Reino Unido", "GBR", 55.3781, -3.4360, 5.4),
    "CF": ("República Centroafricana", "CAF", 6.6111, 20.9394, 5.4),
    "CD": ("República Democrática del Congo", "COD", -4.0383, 21.7587, 4.4),
    "DO": ("República Dominicana", "DOM", 18.7357, -70.1627, 7.0),
    "RE": ("Reunión", "REU", -21.1151, 55.5364, 9.0),
    "RW": ("Ruanda", "RWA", -1.9403, 29.8739, 7.8),
    "RO": ("Rumanía", "ROU", 45.9432, 24.9668, 6.0),
    "RU": ("Rusia", "RUS", 55.7558, 37.6173, 3.5),
    "EH": ("Sáhara Occidental", "ESH", 24.2155, -12.8858, 5.5),
    "WS": ("Samoa", "WSM", -13.7590, -172.1046, 6.0),
    "AS": ("Samoa Americana", "ASM", -14.2710, -170.1322, 7.0),
    "BL": ("San Bartolomé", "BLM", 17.9000, -62.8333, 10.5),
    "KN": ("San Cristóbal y Nieves", "KNA", 17.3578, -62.7830, 9.5),
    "SM": ("San Marino", "SMR", 43.9424, 12.4578, 10.5),
    "MF": ("San Martín (Francia)", "MAF", 18.0708, -63.0501, 10.5),
    "PM": ("San Pedro y Miquelón", "SPM", 46.8852, -56.3159, 9.0),
    "VC": ("San Vicente y las Granadinas", "VCT", 12.9843, -61.2872, 9.5),
    "SH": ("Santa Elena, Ascensión y Tristán de Acuña", "SHN", -15.9650, -5.7089, 8.5),
    "LC": ("Santa Lucía", "LCA", 13.9094, -60.9789, 9.5),
    "ST": ("Santo Tomé y Príncipe", "STP", 0.1864, 6.6131, 8.5),
    "SN": ("Senegal", "SEN", 14.4974, -14.4524, 6.2),
    "RS": ("Serbia", "SRB", 44.0165, 21.0059, 6.8),
    "SC": ("Seychelles", "SYC", -4.6796, 55.4920, 7.5),
    "SL": ("Sierra Leona", "SLE", 8.4606, -11.7799, 7.0),
    "SG": ("Singapur", "SGP", 1.3521, 103.8198, 9.8),
    "SX": ("Sint Maarten", "SXM", 18.0425, -63.0548, 10.5),
    "SY": ("Siria", "SYR", 34.8021, 38.9968, 6.0),
    "SO": ("Somalia", "SOM", 5.1521, 46.1996, 5.0),
    "LK": ("Sri Lanka", "LKA", 7.8731, 80.7718, 6.8),
    "ZA": ("Sudáfrica", "ZAF", -30.5595, 22.9375, 4.7),
    "SD": ("Sudán", "SDN", 12.8628, 30.2176, 4.7),
    "SS": ("Sudán del Sur", "SSD", 6.8770, 31.3070, 5.5),
    "SE": ("Suecia", "SWE", 60.1282, 18.6435, 5.0),
    "CH": ("Suiza", "CHE", 46.8182, 8.2275, 7.0),
    "SR": ("Surinam", "SUR", 3.9193, -56.0278, 6.4),
    "SJ": ("Svalbard y Jan Mayen", "SJM", 77.5536, 23.6703, 4.8),
    "TH": ("Tailandia", "THA", 15.8700, 100.9925, 5.2),
    "TW": ("Taiwán", "TWN", 23.6978, 120.9605, 6.8),
    "TZ": ("Tanzania", "TZA", -6.3690, 34.8888, 5.0),
    "TJ": ("Tayikistán", "TJK", 38.8610, 71.2761, 6.0),
    "IO": ("Territorio Británico del Océano Índico", "IOT", -6.3432, 71.8765, 8.0),
    "TF": ("Territorios Australes Franceses", "ATF", -49.2804, 69.3486, 5.5),
    "TL": ("Timor Oriental", "TLS", -8.8742, 125.7275, 7.5),
    "TG": ("Togo", "TGO", 8.6195, 0.8248, 6.8),
    "TK": ("Tokelau", "TKL", -9.2002, -171.8484, 8.5),
    "TO": ("Tonga", "TON", -21.1790, -175.1982, 6.0),
    "TT": ("Trinidad y Tobago", "TTO", 10.6918, -61.2225, 8.0),
    "TN": ("Túnez", "TUN", 33.8869, 9.5375, 6.0),
    "TM": ("Turkmenistán", "TKM", 38.9697, 59.5563, 5.3),
    "TR": ("Turquía", "TUR", 38.9637, 35.2433, 5.0),
    "TV": ("Tuvalu", "TUV", -7.1095, 177.6493, 7.0),
    "UA": ("Ucrania", "UKR", 48.3794, 31.1656, 5.0),
    "UG": ("Uganda", "UGA", 1.3733, 32.2903, 6.2),
    "UY": ("Uruguay", "URY", -32.5228, -55.7658, 6.2),
    "UZ": ("Uzbekistán", "UZB", 41.3775, 64.5853, 5.0),
    "VU": ("Vanuatu", "VUT", -15.3767, 166.9592, 5.5),
    "VE": ("Venezuela", "VEN", 6.4238, -66.5897, 5.0),
    "VN": ("Vietnam", "VNM", 14.0583, 108.2772, 5.0),
    "WF": ("Wallis y Futuna", "WLF", -13.7687, -177.1561, 7.0),
    "YE": ("Yemen", "YEM", 15.5527, 48.5164, 5.4),
    "DJ": ("Yibuti", "DJI", 11.8251, 42.5903, 7.8),
    "ZM": ("Zambia", "ZMB", -13.1339, 27.8493, 5.2),
    "ZW": ("Zimbabue", "ZWE", -19.0154, 29.1549, 5.6),
}


def _bandera_iso2(codigo):
    codigo = str(codigo or "").strip().upper()
    if len(codigo) != 2 or not codigo.isalpha():
        return "🌍"
    return "".join(chr(ord(ch) + 127397) for ch in codigo)


# Catálogo único de países: lo comparten el selector lateral y el HUD flotante.
PAISES_MAPA = {
    "🌍 Sur de Europa":          {"lat": 42.0, "lon": 10.0, "zoom": 4.2},
    "🌍 Norte de Europa":        {"lat": 62.0, "lon": 15.0, "zoom": 4.0},
    "🌍 Europa Central":         {"lat": 50.0, "lon": 15.0, "zoom": 4.8},
    "🌍 Islas Canarias":         {"lat": 28.3, "lon": -15.5, "zoom": 6.5},
    "🌍 Oriente Medio":          {"lat": 29.0, "lon": 42.0, "zoom": 4.2},
    "🌍 Sudeste Asiático":       {"lat": 10.0, "lon": 112.0, "zoom": 3.8},
    "🌍 América Central":        {"lat": 15.0, "lon": -85.0, "zoom": 4.8},
    "🌍 Caribe":                 {"lat": 19.0, "lon": -73.0, "zoom": 4.8},
    "🌍 Centroamérica y Caribe": {"lat": 17.0, "lon": -80.0, "zoom": 4.2},
    "🌐 Vista Mundial (Todas las estaciones)": {"lat": 15.0, "lon": 0.0, "zoom": 2.0},
}
CODIGOS_ISO3_PAISES_MAPA = {}

for _iso2, (_nombre_es, _iso3, _lat_p, _lon_p, _zoom_p) in sorted(
    CATALOGO_MUNDIAL_ISO2.items(), key=lambda item: item[1][0]
):
    _etiqueta_p = f"{_bandera_iso2(_iso2)} {_nombre_es}"
    PAISES_MAPA[_etiqueta_p] = {"lat": _lat_p, "lon": _lon_p, "zoom": _zoom_p}
    CODIGOS_ISO3_PAISES_MAPA[_etiqueta_p] = _iso3


# ---------------------------------------------------------------------------
# COMPONENTE DE TECLADO Y HUD FLOTANTE (INICIALIZADO UNA SOLA VEZ POR SERVIDOR)
# ---------------------------------------------------------------------------
HTML_COMPONENTE_TECLADO = """<!doctype html>
<html><head><meta charset="utf-8"></head><body>
<script>
(function () {
  const parentWindow = window.parent;
  // Cada ejecución del componente Streamlit tiene una instancia nueva.
  // El HUD vive en el documento padre, así que debe reconstruirse cuando
  // cambia la instancia para no conservar handlers ligados a un iframe antiguo.
  const idInstanciaHud = `${Date.now()}-${Math.random().toString(36).slice(2)}`;
  let ultimoEvento = 0;
  let secuenciaEvento = 0;
  let ultimaSecuenciaAck = 0;
  function enviar(valor) {
    parentWindow.postMessage({
      isStreamlitMessage: true,
      type: "streamlit:setComponentValue",
      value: valor
    }, "*");
  }
  function listo() {
    parentWindow.postMessage({
      isStreamlitMessage: true,
      type: "streamlit:componentReady",
      apiVersion: 1
    }, "*");
  }
  function iluminarBotonTiempo(tecla) {
    try {
      const doc = parentWindow.document;
      const textoObjetivo =
        tecla === "ArrowLeft" ? "◀ 30m" :
        tecla === "ArrowRight" ? "30m ▶" :
        "Último";
      const botones = doc.querySelectorAll('[data-testid="stSidebar"] button, #metar-hud-colapsado button');
      botones.forEach((btn) => {
        const txt = (btn.innerText || btn.textContent || "").trim();
        if (txt === textoObjetivo) {
          if (btn._flashTimeout) clearTimeout(btn._flashTimeout);
          btn.style.setProperty("background", "rgba(56, 189, 248, 0.32)", "important");
          btn.style.setProperty("background-color", "rgba(56, 189, 248, 0.32)", "important");
          btn.style.setProperty("border-color", "#38BDF8", "important");
          btn.style.setProperty("color", "#F0F9FF", "important");
          btn.style.setProperty("box-shadow", "0 0 10px rgba(56, 189, 248, 0.55)", "important");
          btn.style.setProperty("transform", "scale(0.96)", "important");
          btn._flashTimeout = setTimeout(() => {
            if (btn.closest("#metar-hud-colapsado")) {
              btn.style.background = "#252C38";
              btn.style.borderColor = "#384354";
              btn.style.color = "#E2E8F0";
              btn.style.boxShadow = "";
              btn.style.transform = "";
            } else {
              btn.style.removeProperty("background");
              btn.style.removeProperty("background-color");
              btn.style.removeProperty("border-color");
              btn.style.removeProperty("color");
              btn.style.removeProperty("box-shadow");
              btn.style.removeProperty("transform");
            }
          }, 180);
        }
      });
    } catch (e) {}
  }

  parentWindow.document.addEventListener("pointerdown", function (evento) {
    const btn = evento.target && evento.target.closest
      ? evento.target.closest("button")
      : null;
    if (!btn) return;
    const texto = (btn.innerText || btn.textContent || "").trim();
    if (texto === "◀ 30m") iluminarBotonTiempo("ArrowLeft");
    else if (texto === "30m ▶") iluminarBotonTiempo("ArrowRight");
    else if (texto === "Último") iluminarBotonTiempo("5");
  }, true);

  let timerTeclaTiempo = null;
  function formatearHoraYDesfaseLocal(idx) {
    if (!baseTiempoMsActual) return;
    const tMs = baseTiempoMsActual + idx * 1800000;
    const d = new Date(tMs);
    const dd = String(d.getUTCDate()).padStart(2, "0");
    const mm = String(d.getUTCMonth() + 1).padStart(2, "0");
    const hh = String(d.getUTCHours()).padStart(2, "0");
    const mi = String(d.getUTCMinutes()).padStart(2, "0");
    horaTextoActual = `${dd}/${mm} · ${hh}:${mi} UTC`;
    const maxIdx = Math.max(0, totalTiemposActual - 1);
    const mins = Math.max(0, (maxIdx - idx) * 30);
    if (mins === 0) {
      desfaseTextoActual = "Último dato";
      esUltimoActual = true;
    } else {
      const h = Math.floor(mins / 60);
      const m = mins % 60;
      desfaseTextoActual = "−" + [h ? `${h}h` : "", m ? `${m}m` : ""].filter(Boolean).join(" ");
      esUltimoActual = false;
    }
  }

  const ATAJOS_VARIABLES_DIRECTOS = {
    "KeyS": "Símbolos",
    "KeyT": "Temperatura",
    "KeyD": "Temp 24h",
    "KeyP": "Presión",
    "KeyV": "Visibilidad",
    "KeyH": "Humedad",
    "KeyW": "Viento"
  };

  function normalizarTeclaNavegacion(evento) {
    if (evento.ctrlKey || evento.metaKey || evento.altKey) return null;
    if (evento.key === "5" || evento.code === "Digit5" || evento.code === "Numpad5") return "5";
    if (evento.key === "8" || evento.code === "Digit8" || evento.code === "Numpad8") return "ArrowUp";
    if (evento.key === "2" || evento.code === "Digit2" || evento.code === "Numpad2") return "ArrowDown";
    if (evento.key === "4" || evento.code === "Digit4" || evento.code === "Numpad4") return "ArrowLeft";
    if (evento.key === "6" || evento.code === "Digit6" || evento.code === "Numpad6") return "ArrowRight";
    if (ATAJOS_VARIABLES_DIRECTOS[evento.code]) return ATAJOS_VARIABLES_DIRECTOS[evento.code];
    const letra = String(evento.key || "").toUpperCase();
    if (letra === "S") return "Símbolos";
    if (letra === "T") return "Temperatura";
    if (letra === "D") return "Temp 24h";
    if (letra === "P") return "Presión";
    if (letra === "V") return "Visibilidad";
    if (letra === "H") return "Humedad";
    if (letra === "W") return "Viento";
    return evento.key;
  }

  function manejarTecla(evento) {
    const teclaNormalizada = normalizarTeclaNavegacion(evento);
    const esVariableDirecta = VARIABLES_PANEL.includes(teclaNormalizada);
    if (!esVariableDirecta && !["ArrowLeft", "ArrowRight", "ArrowUp", "ArrowDown", "5"].includes(teclaNormalizada)) return;
    const objetivo = evento.target;
    const etiqueta = (objetivo && objetivo.tagName || "").toLowerCase();
    const tipoInput = (objetivo && objetivo.type || "").toLowerCase();
    if ((etiqueta === "input" && tipoInput !== "range") || etiqueta === "textarea" ||
        (objetivo && objetivo.isContentEditable)) return;
    if (parentWindow.document && parentWindow.document.activeElement && typeof parentWindow.document.activeElement.blur === "function") {
      parentWindow.document.activeElement.blur();
    }
    if (objetivo && typeof objetivo.blur === "function") {
      objetivo.blur();
    }
    const ahora = Date.now();
    if (ahora - ultimoEvento < 45) return;
    ultimoEvento = ahora;
    secuenciaEvento += 1;
    evento.preventDefault();
    evento.stopPropagation();
    evento.stopImmediatePropagation();
    let variableDestino = variableActivaActual;
    if (teclaNormalizada === "ArrowLeft" || teclaNormalizada === "ArrowRight") {
      iluminarBotonTiempo(teclaNormalizada);
      const deltaT = teclaNormalizada === "ArrowLeft" ? -1 : 1;
      indiceTiempoActual = Math.max(0, Math.min(totalTiemposActual - 1, indiceTiempoActual + deltaT));
      formatearHoraYDesfaseLocal(indiceTiempoActual);
      actualizarContenidoHud();
      if (timerTeclaTiempo) clearTimeout(timerTeclaTiempo);
      const seqEnvio = secuenciaEvento;
      const idxDestino = indiceTiempoActual;
      timerTeclaTiempo = setTimeout(() => {
        enviar({
          tecla: "SliderTiempo",
          indice_tiempo: idxDestino,
          variable_destino: variableDestino,
          instante: Date.now(),
          secuencia: seqEnvio
        });
      }, 35);
      return;
    } else if (teclaNormalizada === "5") {
      iluminarBotonTiempo("5");
      indiceTiempoActual = Math.max(0, Math.min(totalTiemposActual - 1, indiceUltimoRadarActual));
      formatearHoraYDesfaseLocal(indiceTiempoActual);
      actualizarContenidoHud();
    } else if (esVariableDirecta) {
      variableDestino = teclaNormalizada;
      variableActivaActual = variableDestino;
      ultimaLeyendaPintada = null;
      actualizarContenidoHud();
    } else if (teclaNormalizada === "ArrowUp" || teclaNormalizada === "ArrowDown") {
      const idxActual = Math.max(0, VARIABLES_PANEL.indexOf(variableActivaActual));
      const delta = teclaNormalizada === "ArrowUp" ? -1 : 1;
      const idxNuevo = (idxActual + delta + VARIABLES_PANEL.length) % VARIABLES_PANEL.length;
      variableDestino = VARIABLES_PANEL[idxNuevo];
      variableActivaActual = variableDestino;
      ultimaLeyendaPintada = null;
      actualizarContenidoHud();
    }
    enviar({
      tecla: teclaNormalizada,
      variable_destino: variableDestino,
      instante: ahora,
      secuencia: secuenciaEvento
    });
  }
  const VARIABLES_PANEL = [
    "Símbolos", "Temperatura", "Temp 24h",
    "Presión", "Visibilidad", "Humedad", "Viento"
  ];
  const ICONOS_VARIABLES_SVG = {
    "Símbolos": '<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" style="flex-shrink:0;"><circle cx="12" cy="12" r="4"/><path d="M12 2v2"/><path d="M12 20v2"/><path d="m4.93 4.93 1.41 1.41"/><path d="m17.66 17.66 1.41 1.41"/><path d="M2 12h2"/><path d="M20 12h2"/><path d="m6.34 17.66-1.41 1.41"/><path d="m19.07 4.93-1.41 1.41"/></svg>',
    "Temperatura": '<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" style="flex-shrink:0;"><path d="M10 4v10.54a4 4 0 1 1-4 0V4a2 2 0 0 1 4 0Z"/><path d="M15 6h4"/><path d="M15 10h3"/><path d="M15 14h4"/></svg>',
    "Temp 24h": '<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" style="flex-shrink:0;"><path d="M10 4v10.54a4 4 0 1 1-4 0V4a2 2 0 0 1 4 0Z"/><path d="m15 9 3-3 3 3"/><path d="M18 6v11"/></svg>',
    "Presión": '<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" style="flex-shrink:0;"><path d="M12 2v7"/><path d="m9 6 3 3 3-3"/><path d="M4 12h16"/><path d="M12 22v-7"/><path d="m9 18 3-3 3 3"/></svg>',
    "Visibilidad": '<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" style="flex-shrink:0;"><path d="M2.062 12.348a1 1 0 0 1 0-.696 10.75 10.75 0 0 1 19.876 0 1 1 0 0 1 0 .696 10.75 10.75 0 0 1-19.876 0"/><circle cx="12" cy="12" r="3"/></svg>',
    "Humedad": '<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" style="flex-shrink:0;"><path d="M12 2.69l5.66 5.66a8 8 0 1 1-11.31 0z"/></svg>',
    "Viento": '<svg width="15" height="15" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" style="flex-shrink:0;"><path d="M17.7 7.7a2.5 2.5 0 1 1 1.8 4.3H2"/><path d="M9.6 4.6A2 2 0 1 1 11 8H2"/><path d="M12.6 19.4A2 2 0 1 0 14 16H2"/></svg>'
  };
  let variableActivaActual = "Símbolos";
  let mostrarEtiquetasActual = false;
  let horaTextoActual = "";
  let desfaseTextoActual = "Último dato";
  let esUltimoActual = true;
  let indiceTiempoActual = 72;
  let totalTiemposActual = 73;
  let indiceUltimoRadarActual = 72;
  let baseTiempoMsActual = 0;
  let arrastrandoSliderHud = false;
  let timerSliderHud = null;
  let ultimaLeyendaPintada = null;
  let actualizandoDomHud = false;

  function asegurarSliderSidebar(doc) {
    const host = doc.getElementById("metar-sidebar-slider-host");
    if (!host) return null;

    // El panel lateral puede reconstruirse al seleccionar un país/región.
    // No reutilizar un slider global que conserve listeners de un iframe viejo:
    // buscarlo dentro del host actual y exigir que pertenezca a esta instancia.
    let sliderSb = host.querySelector("#metar-sidebar-slider");
    if (sliderSb && sliderSb.getAttribute("data-slider-owner") !== idInstanciaHud) {
      sliderSb.remove();
      sliderSb = null;
    }
    if (!sliderSb) {
      sliderSb = doc.createElement("input");
      sliderSb.id = "metar-sidebar-slider";
      sliderSb.setAttribute("data-slider-owner", idInstanciaHud);
      sliderSb.className = "metar-time-range";
      sliderSb.type = "range";
      sliderSb.min = "0";
      sliderSb.step = "1";
      sliderSb.title = "Deslizar hora del mapa (−36h a Ahora)";
      const emitirSb = (nuevoIdx, inmediato) => {
        indiceTiempoActual = Number(nuevoIdx);
        formatearHoraYDesfaseLocal(indiceTiempoActual);
        actualizarContenidoHud();
        const despachar = () => {
          const ahora = Date.now();
          secuenciaEvento += 1;
          enviar({
            tecla: "SliderTiempo",
            indice_tiempo: indiceTiempoActual,
            instante: ahora,
            secuencia: secuenciaEvento
          });
        };
        if (timerSliderHud) clearTimeout(timerSliderHud);
        if (inmediato) {
          despachar();
        } else {
          timerSliderHud = setTimeout(despachar, 45);
        }
      };
      sliderSb.addEventListener("pointerdown", () => { arrastrandoSliderHud = true; });
      sliderSb.addEventListener("input", (ev) => {
        // Actualizar solo la presentación durante el arrastre. No provocar
        // un rerun de Streamlit hasta que el usuario suelte el deslizador.
        arrastrandoSliderHud = true;
        indiceTiempoActual = Number(ev.target.value);
        formatearHoraYDesfaseLocal(indiceTiempoActual);
        actualizarContenidoHud();
      });
      sliderSb.addEventListener("change", (ev) => {
        arrastrandoSliderHud = false;
        emitirSb(ev.target.value, true);
      });
      sliderSb.addEventListener("pointerup", () => { arrastrandoSliderHud = false; });
      host.appendChild(sliderSb);
    }
    return sliderSb;
  }

  function actualizarBarraRojaHud() {
    try {
      const doc = parentWindow.document;
      const maxIdx = Math.max(1, totalTiemposActual - 1);
      const idxClamped = Math.max(0, Math.min(maxIdx, Number(indiceTiempoActual)));
      const pct = (idxClamped / maxIdx) * 100;
      const grad = `linear-gradient(90deg, #FF4B4B 0%, #FF4B4B ${pct}%, #334155 ${pct}%, #334155 100%)`;

      const sliderHud = doc.getElementById("metar-hud-slider");
      if (sliderHud) {
        sliderHud.max = String(maxIdx);
        if (!arrastrandoSliderHud) {
          sliderHud.value = String(idxClamped);
        }
        sliderHud.style.setProperty("background", grad, "important");
      }

      const sliderSb = asegurarSliderSidebar(doc);
      if (sliderSb) {
        sliderSb.max = String(maxIdx);
        if (!arrastrandoSliderHud) {
          sliderSb.value = String(idxClamped);
        }
        sliderSb.style.setProperty("background", grad, "important");
      }
    } catch (e) {}
  }

  const LEYENDAS_HUD = {
    "Temperatura": {
      titulo: "Temperatura",
      unidad: "°C",
      tipo: "gradiente",
      gradiente: "linear-gradient(90deg, #9370DB 0%, #6495ED 14.3%, #00BFFF 28.6%, #32CD32 42.9%, #FFD700 57.1%, #FF7F50 78.6%, #DC143C 100%)",
      etiquetas: ["−20", "−10", "0", "10", "20", "35", "40+"],
      nota: "Tonos fríos a cálidos: temperaturas bajas a altas."
    },
    "Temp 24h": {
      titulo: "Cambio de temperatura",
      unidad: "°C en 24 h",
      tipo: "gradiente",
      gradiente: "linear-gradient(90deg, #0000FF 0%, #87CEFA 25%, #FFFFFF 50%, #FFA500 75%, #FF0000 100%)",
      etiquetas: ["−15", "−7,5", "0", "+7,5", "+15"],
      nota: "Azul: descenso · blanco: sin cambio · rojo: ascenso."
    },
    "Presión": {
      titulo: "Presión atmosférica",
      unidad: "hPa",
      tipo: "gradiente",
      gradiente: "linear-gradient(90deg, #0000FF 0%, #FFFFFF 50%, #FF0000 100%)",
      etiquetas: ["≤998", "1013", "≥1028"],
      nota: "Azul: baja presión · blanco: normal · rojo: alta presión."
    },
    "Visibilidad": {
      titulo: "Visibilidad",
      unidad: "km",
      tipo: "bloques",
      bloques: [
        { color: "#991B1B", rango: "<1" },
        { color: "#EF4444", rango: "1–2" },
        { color: "#F97316", rango: "2–4" },
        { color: "#EAB308", rango: "4–6" },
        { color: "#16A34A", rango: "6–8" },
        { color: "#0EA5E9", rango: "≥8" }
      ],
      nota: "Rojo: visibilidad muy reducida · azul: visibilidad ≥8 km."
    },
    "Humedad": {
      titulo: "Humedad relativa",
      unidad: "%",
      tipo: "gradiente",
      gradiente: "linear-gradient(90deg, #DC2323 0%, #F57D23 25%, #F5D22D 50%, #46B95F 70%, #2DAACD 85%, #1437B4 100%)",
      etiquetas: ["0", "25", "50", "70", "85", "100"],
      nota: "Rojo: aire seco · amarillo: intermedio · azul: húmedo."
    },
    "Viento": {
      titulo: "Velocidad del viento",
      unidad: "nudos (kt)",
      tipo: "bloques",
      bloques: [
        { color: "#50B4EB", rango: "1–4" },
        { color: "#00BEC8", rango: "5–9" },
        { color: "#28BE64", rango: "10–14" },
        { color: "#F5BE23", rango: "15–19" },
        { color: "#F28C28", rango: "20–24" },
        { color: "#DC2D2D", rango: "≥25" }
      ],
      nota: "Calma (0 kt): aro blanco con punto central. Velocidad en kt; tonos cálidos indican más viento."
    },
    "Símbolos": {
      titulo: "Tiempo presente",
      unidad: "METAR",
      tipo: "texto",
      nota: "Iconos meteorológicos según condiciones observadas en cada estación."
    }
  };

  function pulsarBotonSidebarPorTexto(textoObjetivo) {
    try {
      const doc = parentWindow.document;
      const sidebar = doc.querySelector('[data-testid="stSidebar"]');
      if (!sidebar) return false;
      const botones = sidebar.querySelectorAll("button");
      for (const btn of botones) {
        const txt = (btn.innerText || btn.textContent || "").trim();
        if (txt === textoObjetivo) {
          btn.click();
          return true;
        }
      }
    } catch (e) {}
    return false;
  }

  function pintarBotonActivo(nombreActivo) {
    if (!nombreActivo) return;
    try {
      const doc = parentWindow.document;
      const sidebar = doc.querySelector('[data-testid="stSidebar"]');
      if (sidebar) {
        const botones = sidebar.querySelectorAll("button");
        botones.forEach((btn) => {
          const texto = (btn.innerText || btn.textContent || "").trim();
          if (!VARIABLES_PANEL.includes(texto)) return;
          const contenedorTexto = btn.querySelector("p") || btn.querySelector("div") || btn;
          if (contenedorTexto && !contenedorTexto.querySelector(".metar-var-svg") && ICONOS_VARIABLES_SVG[texto]) {
            const spanIcon = doc.createElement("span");
            spanIcon.className = "metar-var-svg";
            spanIcon.innerHTML = ICONOS_VARIABLES_SVG[texto];
            Object.assign(spanIcon.style, {
              display: "inline-flex",
              alignItems: "center",
              marginRight: "6px",
              verticalAlign: "middle",
              flexShrink: "0"
            });
            contenedorTexto.style.display = "inline-flex";
            contenedorTexto.style.alignItems = "center";
            contenedorTexto.style.justifyContent = "center";
            contenedorTexto.style.gap = "2px";
            contenedorTexto.insertBefore(spanIcon, contenedorTexto.firstChild);
          }
          const iconoSpan = btn.querySelector(".metar-var-svg");
          if (doc.activeElement === btn && typeof btn.blur === "function") {
            btn.blur();
          }
          if (texto === nombreActivo) {
            btn.style.setProperty("background", "rgba(56, 189, 248, 0.20)", "important");
            btn.style.setProperty("background-color", "rgba(56, 189, 248, 0.20)", "important");
            btn.style.setProperty("border", "1.5px solid #38BDF8", "important");
            btn.style.setProperty("color", "#F0F9FF", "important");
            btn.style.setProperty("font-weight", "600", "important");
            btn.style.setProperty("box-shadow", "0 0 0 1px rgba(56, 189, 248, 0.22)", "important");
            if (iconoSpan) iconoSpan.style.color = "#38BDF8";
          } else {
            btn.style.setProperty("background", "#252C38", "important");
            btn.style.setProperty("background-color", "#252C38", "important");
            btn.style.setProperty("border", "1px solid #384354", "important");
            btn.style.setProperty("color", "#DCE3EC", "important");
            btn.style.setProperty("font-weight", "500", "important");
            btn.style.setProperty("box-shadow", "none", "important");
            if (iconoSpan) iconoSpan.style.color = "#94A3B8";
          }
        });
      }
      actualizarBarraRojaHud();
      const hudVars = doc.querySelectorAll("[data-metar-hud-var]");
      hudVars.forEach((el) => {
        const v = el.getAttribute("data-metar-hud-var");
        const iconBox = el.querySelector(".metar-hud-svg");
        if (v === nombreActivo) {
          el.style.background = "rgba(56, 189, 248, 0.24)";
          el.style.borderColor = "#38BDF8";
          el.style.color = "#F0F9FF";
          el.style.fontWeight = "700";
          if (iconBox) iconBox.style.color = "#38BDF8";
        } else {
          el.style.background = "#1E242E";
          el.style.borderColor = "#334155";
          el.style.color = "#CBD5E1";
          el.style.fontWeight = "500";
          if (iconBox) iconBox.style.color = "#94A3B8";
        }
      });
    } catch (e) {}
  }

  function actualizarContenidoHud() {
    if (actualizandoDomHud) return;
    actualizandoDomHud = true;
    try {
      const doc = parentWindow.document;
      const elHora = doc.getElementById("metar-hud-hora");
      const elDesfase = doc.getElementById("metar-hud-desfase");
      const elLeyenda = doc.getElementById("metar-hud-leyenda");
      actualizarBarraRojaHud();
      const checkEtiquetasHud = doc.getElementById("metar-hud-check-etiquetas");
      if (checkEtiquetasHud && checkEtiquetasHud.checked !== mostrarEtiquetasActual) {
        checkEtiquetasHud.checked = mostrarEtiquetasActual;
      }
      if (elHora && horaTextoActual && elHora.textContent !== horaTextoActual) {
        elHora.textContent = horaTextoActual;
      }
      if (elDesfase && elDesfase.textContent !== desfaseTextoActual) {
        elDesfase.textContent = desfaseTextoActual;
        elDesfase.style.background = esUltimoActual
          ? "rgba(52, 211, 153, 0.16)"
          : "rgba(255, 75, 75, 0.16)";
        elDesfase.style.borderColor = esUltimoActual
          ? "rgba(52, 211, 153, 0.42)"
          : "rgba(255, 75, 75, 0.42)";
        elDesfase.style.color = esUltimoActual ? "#6EE7B7" : "#FF8A8A";
      }
      if (elLeyenda && variableActivaActual && ultimaLeyendaPintada !== variableActivaActual) {
        ultimaLeyendaPintada = variableActivaActual;
        const cfg = LEYENDAS_HUD[variableActivaActual] || LEYENDAS_HUD["Símbolos"];
        let cuerpoHtml = "";
        if (cfg.tipo === "gradiente") {
          const spans = cfg.etiquetas.map(t => `<span>${t}</span>`).join("");
          cuerpoHtml = `
            <div style="height:8px;border-radius:999px;background:${cfg.gradiente};margin:5px 0 4px 0;"></div>
            <div style="display:flex;justify-content:space-between;font-size:10px;color:#94A3B8;font-variant-numeric:tabular-nums;">
              ${spans}
            </div>
          `;
        } else if (cfg.tipo === "bloques") {
          const cols = cfg.bloques.map(b => `
            <div style="flex:1;text-align:center;">
              <div style="height:8px;border-radius:3px;background:${b.color};"></div>
              <div style="font-size:9.5px;color:#94A3B8;margin-top:3px;">${b.rango}</div>
            </div>
          `).join("");
          cuerpoHtml = `<div style="display:flex;gap:3px;margin:5px 0 2px 0;">${cols}</div>`;
        }
        elLeyenda.innerHTML = `
          <div style="display:flex;justify-content:space-between;align-items:center;gap:10px;">
            <span style="font-size:12px;font-weight:700;color:#F1F5F9;display:flex;align-items:center;gap:6px;">
              <span style="width:7px;height:7px;border-radius:50%;background:#38BDF8;display:inline-block;"></span>
              ${cfg.titulo}
            </span>
            <span style="font-size:10.5px;font-weight:700;color:#7DD3FC;background:rgba(56,189,248,0.14);border:1px solid rgba(56,189,248,0.32);padding:1px 7px;border-radius:999px;">
              ${cfg.unidad}
            </span>
          </div>
          ${cuerpoHtml}
          <div style="font-size:10.5px;color:#94A3B8;margin-top:5px;line-height:1.3;">
            ${cfg.nota}
          </div>
        `;
      }
      pintarBotonActivo(variableActivaActual);
    } catch (e) {} finally {
      actualizandoDomHud = false;
    }
  }

  window.addEventListener("message", function (event) {
    if (event.data && event.data.type === "streamlit:render") {
      const args = event.data.args || {};
      const seqAck = Number(args.secuencia_procesada || 0);
      if (seqAck > ultimaSecuenciaAck) {
        ultimaSecuenciaAck = seqAck;
      }
      if (
        seqAck >= secuenciaEvento &&
        args.variable_activa &&
        VARIABLES_PANEL.includes(args.variable_activa)
      ) {
        variableActivaActual = args.variable_activa;
      }
      if (seqAck >= secuenciaEvento && args.mostrar_etiquetas !== undefined) {
        mostrarEtiquetasActual = Boolean(args.mostrar_etiquetas);
      }
      if (args.hora_texto !== undefined) horaTextoActual = args.hora_texto;
      if (args.desfase_texto !== undefined) desfaseTextoActual = args.desfase_texto;
      if (args.es_ultimo !== undefined) esUltimoActual = Boolean(args.es_ultimo);
      if (args.total_tiempos !== undefined) totalTiemposActual = Math.max(2, Number(args.total_tiempos));
      if (args.indice_ultimo_radar !== undefined) indiceUltimoRadarActual = Number(args.indice_ultimo_radar);
      if (args.base_tiempo_ms !== undefined) baseTiempoMsActual = Number(args.base_tiempo_ms);
      if (Array.isArray(args.urls_precarga_radar)) {
        window.__metarRadarCache = window.__metarRadarCache || {};
        args.urls_precarga_radar.forEach((u) => {
          if (u && !window.__metarRadarCache[u]) {
            const img = new Image();
            img.crossOrigin = "anonymous";
            img.src = u;
            window.__metarRadarCache[u] = img;
          }
        });
      }
      if (!arrastrandoSliderHud && seqAck >= secuenciaEvento && args.indice_tiempo !== undefined) {
        indiceTiempoActual = Number(args.indice_tiempo);
      }
      actualizarContenidoHud();
      parentWindow.requestAnimationFrame(actualizarContenidoHud);
      setTimeout(() => pintarBotonActivo(variableActivaActual), 50);
    }
  });

  function construirHudFlotante(doc) {
    let hud = doc.getElementById("metar-hud-colapsado");
    // No reutilizar un HUD creado por una ejecución anterior de components.html:
    // sus listeners envían mensajes desde un iframe que Streamlit ya sustituyó.
    if (hud && hud.getAttribute("data-hud-owner") === idInstanciaHud) return hud;
    if (hud) hud.remove();

    if (!doc.getElementById("metar-hud-slider-styles")) {
      const styleSlider = doc.createElement("style");
      styleSlider.id = "metar-hud-slider-styles";
      styleSlider.textContent = `
        #metar-hud-slider {
          -webkit-appearance: none;
          appearance: none;
          width: 100%;
          height: 5px;
          border-radius: 999px;
          background: #FF4B4B;
          outline: none;
          cursor: pointer;
          margin: 4px 0 2px 0;
        }
        #metar-hud-slider::-webkit-slider-thumb {
          -webkit-appearance: none;
          appearance: none;
          width: 14px;
          height: 14px;
          border-radius: 50%;
          background: #FF4B4B;
          border: 2px solid #F8FAFC;
          box-shadow: 0 0 0 2px rgba(255, 75, 75, 0.35);
          cursor: pointer;
          transition: transform 0.1s ease;
        }
        #metar-hud-slider::-webkit-slider-thumb:hover {
          transform: scale(1.15);
        }
        #metar-hud-slider::-moz-range-thumb {
          width: 14px;
          height: 14px;
          border-radius: 50%;
          background: #FF4B4B;
          border: 2px solid #F8FAFC;
          box-shadow: 0 0 0 2px rgba(255, 75, 75, 0.35);
          cursor: pointer;
        }
      `;
      doc.head.appendChild(styleSlider);
    }

    hud = doc.createElement("div");
    hud.id = "metar-hud-colapsado";
    hud.setAttribute("data-hud-version", "v7");
    hud.setAttribute("data-hud-owner", idInstanciaHud);
    Object.assign(hud.style, {
      position: "fixed",
      top: "12px",
      left: "12px",
      zIndex: "1000000",
      display: "none",
      flexDirection: "column",
      gap: "8px",
      // El HUD contiene controles reales. El contenedor también debe aceptar
      // eventos de puntero; depender solo del pointer-events de sus hijos
      // puede dejar el panel visible pero sin clics tras un rerun de Streamlit.
      pointerEvents: "auto",
      fontFamily: "system-ui, -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif"
    });

    const filaTop = doc.createElement("div");
    Object.assign(filaTop.style, {
      display: "flex",
      flexWrap: "wrap",
      alignItems: "center",
      gap: "6px",
      pointerEvents: "auto"
    });

    const btnPanel = doc.createElement("button");
    btnPanel.id = "metar-reabrir-sidebar-btn";
    btnPanel.type = "button";
    btnPanel.innerHTML = "&#9776;&nbsp;Panel";
    btnPanel.title = "Mostrar panel lateral completo";
    Object.assign(btnPanel.style, {
      background: "#1E242E",
      color: "#F1F5F9",
      border: "1px solid #38BDF8",
      borderRadius: "8px",
      padding: "6px 12px",
      fontSize: "12.5px",
      fontWeight: "700",
      cursor: "pointer",
      boxShadow: "0 4px 14px rgba(0, 0, 0, 0.55)",
      display: "flex",
      alignItems: "center",
      height: "32px"
    });
    btnPanel.addEventListener("mouseenter", () => { btnPanel.style.background = "#2E3746"; });
    btnPanel.addEventListener("mouseleave", () => { btnPanel.style.background = "#1E242E"; });
    btnPanel.addEventListener("click", (ev) => {
      ev.preventDefault();
      ev.stopPropagation();
      if (doc.activeElement && typeof doc.activeElement.blur === "function") {
        doc.activeElement.blur();
      }
      const candidatos = [
        '[data-testid="stExpandSidebarButton"] button',
        '[data-testid="stExpandSidebarButton"]',
        '[data-testid="stSidebarCollapsedControl"] button',
        '[data-testid="stSidebarCollapsedControl"]',
        '[data-testid="collapsedControl"] button',
        '[data-testid="collapsedControl"]',
        'header[data-testid="stHeader"] button',
        'button[aria-label*="Expand"]',
        'button[aria-label*="expand"]',
        'button[aria-label*="sidebar"]',
        'button[aria-label*="Sidebar"]'
      ];
      for (const sel of candidatos) {
        const nodos = doc.querySelectorAll(sel);
        for (const el of nodos) {
          if (el && el.id !== "metar-reabrir-sidebar-btn") {
            mostrarOcultarHud(false);
            el.click();
            setTimeout(actualizarBotonReabrirSidebar, 80);
            setTimeout(actualizarBotonReabrirSidebar, 250);
            return;
          }
        }
      }
    });

    const capsulaTiempo = doc.createElement("div");
    Object.assign(capsulaTiempo.style, {
      display: "flex",
      flexDirection: "column",
      justifyContent: "center",
      gap: "4px",
      background: "rgba(23, 28, 36, 0.92)",
      backdropFilter: "blur(6px)",
      border: "1px solid #2E3746",
      borderRadius: "8px",
      padding: "6px 10px 5px 10px",
      boxShadow: "0 4px 14px rgba(0, 0, 0, 0.5)"
    });

    const filaControlesTiempo = doc.createElement("div");
    Object.assign(filaControlesTiempo.style, {
      display: "flex",
      alignItems: "center",
      gap: "6px"
    });

    const puntoRojo = doc.createElement("span");
    Object.assign(puntoRojo.style, {
      width: "7px",
      height: "7px",
      borderRadius: "50%",
      background: "#FF4B4B",
      display: "inline-block",
      marginLeft: "4px"
    });

    const spanHora = doc.createElement("span");
    spanHora.id = "metar-hud-hora";
    spanHora.textContent = horaTextoActual || "--/-- · --:-- UTC";
    Object.assign(spanHora.style, {
      display: "inline-block",
      width: "118px",
      minWidth: "118px",
      textAlign: "center",
      whiteSpace: "nowrap",
      color: "#F8FAFC",
      fontSize: "12.5px",
      fontWeight: "700",
      fontVariantNumeric: "tabular-nums",
      marginRight: "2px"
    });

    const spanDesfase = doc.createElement("span");
    spanDesfase.id = "metar-hud-desfase";
    spanDesfase.textContent = desfaseTextoActual;
    Object.assign(spanDesfase.style, {
      display: "inline-flex",
      alignItems: "center",
      justifyContent: "center",
      width: "84px",
      minWidth: "84px",
      maxWidth: "84px",
      boxSizing: "border-box",
      whiteSpace: "nowrap",
      textAlign: "center",
      fontSize: "11px",
      fontWeight: "600",
      padding: "1px 6px",
      borderRadius: "999px",
      border: "1px solid rgba(52, 211, 153, 0.42)",
      background: "rgba(52, 211, 153, 0.16)",
      color: "#6EE7B7",
      fontVariantNumeric: "tabular-nums"
    });

    function crearMiniBtnTiempo(label, titulo) {
      const b = doc.createElement("button");
      b.type = "button";
      b.textContent = label;
      b.title = titulo;
      Object.assign(b.style, {
        background: "#252C38",
        color: "#E2E8F0",
        border: "1px solid #384354",
        borderRadius: "6px",
        padding: "2px 8px",
        fontSize: "11.5px",
        fontWeight: "600",
        cursor: "pointer",
        height: "24px"
      });
      b.addEventListener("mouseenter", () => {
        b.style.background = "#334155";
        b.style.borderColor = "#64748B";
      });
      b.addEventListener("mouseleave", () => {
        b.style.background = "#252C38";
        b.style.borderColor = "#384354";
      });
      b.addEventListener("click", (ev) => {
        ev.preventDefault();
        ev.stopPropagation();
        if (doc.activeElement && typeof doc.activeElement.blur === "function") {
          doc.activeElement.blur();
        }
        const teclaMap =
          label === "◀ 30m" ? "ArrowLeft" :
          label === "30m ▶" ? "ArrowRight" : "5";
        iluminarBotonTiempo(teclaMap);
        if (teclaMap === "ArrowLeft" || teclaMap === "ArrowRight") {
          const deltaT = teclaMap === "ArrowLeft" ? -1 : 1;
          indiceTiempoActual = Math.max(0, Math.min(totalTiemposActual - 1, indiceTiempoActual + deltaT));
          formatearHoraYDesfaseLocal(indiceTiempoActual);
          actualizarContenidoHud();
          secuenciaEvento += 1;
          enviar({
            tecla: "SliderTiempo",
            indice_tiempo: indiceTiempoActual,
            variable_destino: variableActivaActual,
            instante: Date.now(),
            secuencia: secuenciaEvento
          });
        } else {
          indiceTiempoActual = Math.max(0, Math.min(totalTiemposActual - 1, indiceUltimoRadarActual));
          formatearHoraYDesfaseLocal(indiceTiempoActual);
          actualizarContenidoHud();
          secuenciaEvento += 1;
          enviar({
            tecla: "5",
            variable_destino: variableActivaActual,
            instante: Date.now(),
            secuencia: secuenciaEvento
          });
        }
      });
      return b;
    }

    filaControlesTiempo.appendChild(crearMiniBtnTiempo("◀ 30m", "Retroceder 30 minutos (←)"));
    filaControlesTiempo.appendChild(crearMiniBtnTiempo("Último", "Ir al último dato disponible (tecla 5)"));
    filaControlesTiempo.appendChild(crearMiniBtnTiempo("30m ▶", "Avanzar 30 minutos (→)"));
    filaControlesTiempo.appendChild(puntoRojo);
    filaControlesTiempo.appendChild(spanHora);
    filaControlesTiempo.appendChild(spanDesfase);

    const filaSliderTiempo = doc.createElement("div");
    Object.assign(filaSliderTiempo.style, {
      display: "flex",
      flexDirection: "column",
      width: "100%",
      marginTop: "1px"
    });

    const sliderHud = doc.createElement("input");
    sliderHud.id = "metar-hud-slider";
    sliderHud.className = "metar-time-range";
    sliderHud.type = "range";
    sliderHud.min = "0";
    sliderHud.max = String(Math.max(1, totalTiemposActual - 1));
    sliderHud.step = "1";
    sliderHud.value = String(indiceTiempoActual);
    sliderHud.title = "Deslizar hora del mapa (−36h a Ahora)";

    function emitirCambioSliderHud(nuevoIdx, inmediato) {
      indiceTiempoActual = Number(nuevoIdx);
      formatearHoraYDesfaseLocal(indiceTiempoActual);
      actualizarContenidoHud();
      const despachar = () => {
        const ahora = Date.now();
        secuenciaEvento += 1;
        enviar({
          tecla: "SliderTiempo",
          indice_tiempo: indiceTiempoActual,
          instante: ahora,
          secuencia: secuenciaEvento
        });
      };
      if (timerSliderHud) clearTimeout(timerSliderHud);
      if (inmediato) {
        despachar();
      } else {
        timerSliderHud = setTimeout(despachar, 45);
      }
    }

    sliderHud.addEventListener("pointerdown", () => { arrastrandoSliderHud = true; });
    sliderHud.addEventListener("input", (ev) => {
      // Mantener fluida la manita: el componente Streamlit solo recibe
      // el valor final al soltar, evitando destruir el listener durante drag.
      arrastrandoSliderHud = true;
      indiceTiempoActual = Number(ev.target.value);
      formatearHoraYDesfaseLocal(indiceTiempoActual);
      actualizarContenidoHud();
    });
    sliderHud.addEventListener("change", (ev) => {
      arrastrandoSliderHud = false;
      emitirCambioSliderHud(ev.target.value, true);
    });
    sliderHud.addEventListener("pointerup", () => { arrastrandoSliderHud = false; });

    const marcasSlider = doc.createElement("div");
    Object.assign(marcasSlider.style, {
      display: "flex",
      justifyContent: "space-between",
      fontSize: "9.5px",
      color: "#94A3B8",
      fontVariantNumeric: "tabular-nums",
      marginTop: "1px",
      lineHeight: "1.1"
    });
    marcasSlider.innerHTML = "<span>−36h</span><span>−24h</span><span>−12h</span><span>Ahora</span>";

    filaSliderTiempo.appendChild(sliderHud);
    filaSliderTiempo.appendChild(marcasSlider);

    capsulaTiempo.appendChild(filaControlesTiempo);
    capsulaTiempo.appendChild(filaSliderTiempo);

    filaTop.style.alignItems = "flex-start";
    filaTop.appendChild(btnPanel);
    filaTop.appendChild(capsulaTiempo);

    const contenedorHudExtra = doc.createElement("div");
    Object.assign(contenedorHudExtra.style, {
      display: "flex",
      flexDirection: "column",
      gap: "6px",
      background: "rgba(23, 28, 36, 0.92)",
      backdropFilter: "blur(6px)",
      border: "1px solid #2E3746",
      borderRadius: "9px",
      padding: "8px 10px",
      boxShadow: "0 4px 14px rgba(0, 0, 0, 0.48)",
      pointerEvents: "auto",
      width: "280px"
    });

    const labelSelectHud = doc.createElement("div");
    labelSelectHud.innerHTML = '<span style="font-size:11px;font-weight:700;color:#F1F5F9;display:flex;align-items:center;gap:5px;"><span style="width:6px;height:6px;border-radius:50%;background:#F59E0B;display:inline-block;"></span>Centrar mapa en país:</span>';
    contenedorHudExtra.appendChild(labelSelectHud);

    const selectPaisHud = doc.createElement("input");
    selectPaisHud.id = "metar-hud-select-pais";
    selectPaisHud.type = "text";
    selectPaisHud.setAttribute("list", "metar-hud-lista-paises");
    selectPaisHud.setAttribute("placeholder", "Escribe o busca un país...");
    Object.assign(selectPaisHud.style, {
      width: "100%", boxSizing: "border-box", background: "#252C38",
      color: "#F1F5F9", border: "1px solid #3D4A5E", borderRadius: "6px",
      padding: "6px 8px", fontSize: "11.5px", fontWeight: "500", outline: "none"
    });

    const listaPaisesHud = doc.createElement("datalist");
    listaPaisesHud.id = "metar-hud-lista-paises";
    const paisesHud = __PAISES_HUD_JSON__;
    listaPaisesHud.innerHTML = paisesHud.map(p => `<option value="${p}"></option>`).join("");
    const normalizarTextoPaisHud = (texto) => texto.toLocaleLowerCase()
      .replace(/[áàä]/g, "a").replace(/[éèë]/g, "e")
      .replace(/[íìï]/g, "i").replace(/[óòö]/g, "o")
      .replace(/[úùü]/g, "u").replace(/ñ/g, "n")
      .replace(/[^a-z0-9]/g, "");
    const buscarPaisHud = (textoCrudo) => {
      const exacto = paisesHud.find(p => p === textoCrudo);
      if (exacto) return exacto;
      const escrito = normalizarTextoPaisHud(textoCrudo);
      if (!escrito) return null;
      return (
        paisesHud.find(p => normalizarTextoPaisHud(p) === escrito) ||
        paisesHud.find(p => normalizarTextoPaisHud(p).startsWith(escrito)) ||
        paisesHud.find(p => normalizarTextoPaisHud(p).includes(escrito)) ||
        null
      );
    };
    let ultimoPaisEnviadoHud = "";
    const aplicarSeleccionPaisHud = (rawVal) => {
      const valor = buscarPaisHud(rawVal);
      if (!valor) return;
      selectPaisHud.value = valor;
      selectPaisHud.blur();
      if (doc.activeElement && typeof doc.activeElement.blur === "function") {
        doc.activeElement.blur();
      }
      if (valor === ultimoPaisEnviadoHud) return;
      ultimoPaisEnviadoHud = valor;
      setTimeout(() => { ultimoPaisEnviadoHud = ""; }, 400);
      secuenciaEvento += 1;
      enviar({
        tecla: "CambiarPaisHud",
        pais_seleccionado: valor,
        instante: Date.now(),
        secuencia: secuenciaEvento
      });
    };
    selectPaisHud.addEventListener("focus", () => {
      selectPaisHud.select();
    });
    selectPaisHud.addEventListener("input", (ev) => {
      if (ev.inputType === "insertReplacementText" || !ev.inputType) {
        aplicarSeleccionPaisHud(ev.target.value);
      }
    });
    selectPaisHud.addEventListener("change", (ev) => {
      aplicarSeleccionPaisHud(ev.target.value);
    });
    selectPaisHud.addEventListener("keydown", (ev) => {
      if (ev.key === "Enter") {
        ev.preventDefault();
        ev.stopPropagation();
        aplicarSeleccionPaisHud(selectPaisHud.value);
      } else if (ev.key === "Escape") {
        selectPaisHud.blur();
      }
    });
    contenedorHudExtra.appendChild(listaPaisesHud);
    contenedorHudExtra.appendChild(selectPaisHud);

    const sincronizarPaisDesdeSidebar = () => {
      try {
        const sidebar = parentWindow.document.querySelector('[data-testid="stSidebar"]');
        if (!sidebar) return;
        const selectores = sidebar.querySelectorAll('[data-testid="stSelectbox"]');
        for (const selector of selectores) {
          const texto = (selector.innerText || selector.textContent || "").trim();
          const normalizado = normalizarTextoPaisHud(texto);
          const coincidencia = paisesHud.find(p => {
            const np = normalizarTextoPaisHud(p);
            return normalizado === np || normalizado.includes(np);
          });
          if (coincidencia && selectPaisHud.value !== coincidencia) {
            selectPaisHud.value = coincidencia;
            break;
          }
        }
      } catch (e) {}
    };
    sincronizarPaisDesdeSidebar();
    const observerPaisSidebar = new MutationObserver(() => sincronizarPaisDesdeSidebar());
    const sidebarParaObservar = parentWindow.document.querySelector('[data-testid="stSidebar"]');
    if (sidebarParaObservar) {
      observerPaisSidebar.observe(sidebarParaObservar, { childList: true, subtree: true, characterData: true });
    }

    const filaToggleHud = doc.createElement("div");
    Object.assign(filaToggleHud.style, {
      display: "flex",
      alignItems: "center",
      justifyContent: "space-between",
      marginTop: "2px",
      borderTop: "1px solid #2B3442",
      paddingTop: "6px"
    });
    filaToggleHud.innerHTML = `
      <span style="font-size:11px;font-weight:600;color:#CBD5E1;display:flex;align-items:center;gap:5px;">
        <span style="width:6px;height:6px;border-radius:50%;background:#34D399;display:inline-block;"></span>Mostrar etiquetas (Texto)
      </span>
    `;
    const checkToggleHud = doc.createElement("input");
    checkToggleHud.type = "checkbox";
    checkToggleHud.id = "metar-hud-check-etiquetas";
    checkToggleHud.checked = false;
    Object.assign(checkToggleHud.style, {
      cursor: "pointer",
      width: "15px",
      height: "15px",
      accentColor: "#34D399"
    });
    checkToggleHud.addEventListener("change", (ev) => {
      secuenciaEvento += 1;
      enviar({
        tecla: "CambiarEtiquetasHud",
        mostrar_etiquetas: ev.target.checked,
        instante: Date.now(),
        secuencia: secuenciaEvento
      });
    });
    filaToggleHud.appendChild(checkToggleHud);
    contenedorHudExtra.appendChild(filaToggleHud);

    const filaVars = doc.createElement("div");
    Object.assign(filaVars.style, {
      display: "flex",
      flexDirection: "column",
      alignItems: "stretch",
      gap: "4px",
      background: "rgba(23, 28, 36, 0.90)",
      backdropFilter: "blur(6px)",
      border: "1px solid #2E3746",
      borderRadius: "9px",
      padding: "6px",
      boxShadow: "0 4px 14px rgba(0, 0, 0, 0.48)",
      pointerEvents: "auto",
      width: "142px"
    });

    VARIABLES_PANEL.forEach((nombreVar) => {
      const pill = doc.createElement("button");
      pill.type = "button";
      pill.setAttribute("data-metar-hud-var", nombreVar);
      const svgHtml = ICONOS_VARIABLES_SVG[nombreVar] || "";
      pill.innerHTML = `<span class="metar-hud-svg" style="display:inline-flex;align-items:center;color:#94A3B8;">${svgHtml}</span><span>${nombreVar}</span>`;
      Object.assign(pill.style, {
        display: "flex",
        alignItems: "center",
        gap: "8px",
        background: "#1E242E",
        color: "#CBD5E1",
        border: "1px solid #334155",
        borderRadius: "6px",
        padding: "5px 10px",
        fontSize: "12px",
        fontWeight: "500",
        textAlign: "left",
        width: "100%",
        cursor: "pointer",
        pointerEvents: "auto",
        transition: "all 0.12s ease"
      });
      pill.addEventListener("mouseenter", () => {
        if (variableActivaActual !== nombreVar) {
          pill.style.background = "#2B3442";
          pill.style.color = "#FFFFFF";
        }
      });
      pill.addEventListener("mouseleave", () => {
        if (variableActivaActual !== nombreVar) {
          pill.style.background = "#1E242E";
          pill.style.color = "#CBD5E1";
        }
      });
      pill.addEventListener("click", (ev) => {
        ev.preventDefault();
        ev.stopPropagation();
        if (doc.activeElement && typeof doc.activeElement.blur === "function") {
          doc.activeElement.blur();
        }
        variableActivaActual = nombreVar;
        ultimaLeyendaPintada = null;
        actualizarContenidoHud();
        secuenciaEvento += 1;
        enviar({
          tecla: nombreVar,
          variable_destino: nombreVar,
          instante: Date.now(),
          secuencia: secuenciaEvento
        });
      });
      filaVars.appendChild(pill);
    });

    hud.appendChild(filaTop);
    hud.appendChild(contenedorHudExtra);
    hud.appendChild(filaVars);
    doc.body.appendChild(hud);

    let leyendaFlotante = doc.getElementById("metar-hud-leyenda");
    if (!leyendaFlotante) {
      leyendaFlotante = doc.createElement("div");
      leyendaFlotante.id = "metar-hud-leyenda";
      Object.assign(leyendaFlotante.style, {
        position: "fixed",
        bottom: "28px",
        left: "14px",
        zIndex: "1000000",
        width: "265px",
        background: "rgba(23, 28, 36, 0.92)",
        backdropFilter: "blur(6px)",
        border: "1px solid #2E3746",
        borderRadius: "9px",
        padding: "9px 11px",
        boxShadow: "0 4px 16px rgba(0, 0, 0, 0.55)",
        fontFamily: "system-ui, -apple-system, BlinkMacSystemFont, 'Segoe UI', sans-serif",
        display: "none",
        pointerEvents: "auto"
      });
      doc.body.appendChild(leyendaFlotante);
    }

    return hud;
  }

  function esSidebarColapsado(doc, sidebar) {
    if (!sidebar) return false;
    const aria = sidebar.getAttribute("aria-expanded");
    if (aria === "false") return true;
    if (aria === "true") return false;
    const rect = sidebar.getBoundingClientRect();
    const style = parentWindow.getComputedStyle(sidebar);
    return (style.display === "none" || style.visibility === "hidden" || rect.width < 40 || rect.right <= 10);
  }

  function mostrarOcultarHud(mostrar) {
    const doc = parentWindow.document;
    const hud = construirHudFlotante(doc);
    const leyendaFlotante = doc.getElementById("metar-hud-leyenda");
    if (!mostrar) {
      if (hud) hud.style.display = "none";
      if (leyendaFlotante) leyendaFlotante.style.display = "none";
      return;
    }
    if (leyendaFlotante && !leyendaFlotante.innerHTML.trim()) {
      ultimaLeyendaPintada = null;
    }
    if (hud) hud.style.display = "flex";
    if (leyendaFlotante) leyendaFlotante.style.display = "block";
    actualizarContenidoHud();
  }

  function actualizarBotonReabrirSidebar() {
    try {
      const doc = parentWindow.document;
      const sidebar = doc.querySelector('[data-testid="stSidebar"]');
      if (!sidebar) return;
      mostrarOcultarHud(esSidebarColapsado(doc, sidebar));
    } catch (e) {}
  }

  function limitarAnchoSidebar() {
    try {
      const doc = parentWindow.document;
      const sidebar = doc.querySelector('[data-testid="stSidebar"]');
      if (!sidebar) return;
      const colapsado = esSidebarColapsado(doc, sidebar);
      sidebar.classList.toggle('metar-sidebar-expanded', !colapsado);
      mostrarOcultarHud(colapsado);
    } catch (e) {}
  }

  try {
    if (parentWindow.__metarManejarTecla) {
      parentWindow.removeEventListener("keydown", parentWindow.__metarManejarTecla, true);
    }
    parentWindow.__metarManejarTecla = manejarTecla;
    parentWindow.addEventListener("keydown", manejarTecla, true);
    let rafPendiente = false;
    const observer = new MutationObserver((mutations) => {
      if (actualizandoDomHud || rafPendiente) return;
      const soloHud = mutations.every((m) => {
        const t = m.target;
        return t && t.closest && (t.closest("#metar-hud-colapsado") || t.closest("#metar-hud-leyenda"));
      });
      if (soloHud) return;
      rafPendiente = true;
      parentWindow.requestAnimationFrame(() => {
        rafPendiente = false;
        if (variableActivaActual) pintarBotonActivo(variableActivaActual);
        actualizarBotonReabrirSidebar();
      });
    });
    const doc = parentWindow.document;

    const sidebarNode = doc.querySelector('[data-testid="stSidebar"]');
    if (sidebarNode) {
      limitarAnchoSidebar();
      const observerAncho = new MutationObserver(() => {
        parentWindow.requestAnimationFrame(limitarAnchoSidebar);
      });
      observerAncho.observe(sidebarNode, { attributes: true, attributeFilter: ['class', 'aria-expanded'] });
      sidebarNode.addEventListener('pointerup', () => setTimeout(limitarAnchoSidebar, 0), true);
      sidebarNode.addEventListener('transitionend', limitarAnchoSidebar);
      parentWindow.addEventListener('resize', limitarAnchoSidebar);
      observer.observe(sidebarNode, {
        childList: true,
        subtree: true,
        attributes: true,
        attributeFilter: ["aria-expanded", "class", "style"]
      });
      sidebarNode.addEventListener("transitionend", actualizarBotonReabrirSidebar);
    }
    doc.addEventListener("click", (ev) => {
      const sidebarBtn = ev.target && ev.target.closest && ev.target.closest('[data-testid="stSidebar"] button');
      if (sidebarBtn && typeof sidebarBtn.blur === "function") {
        setTimeout(() => sidebarBtn.blur(), 30);
      }
      const btn = ev.target && ev.target.closest && ev.target.closest(
        '[data-testid="stSidebarCollapseButton"] button, [data-testid="stSidebarHeader"] button, button[aria-label*="Collapse"], button[aria-label*="Close"]'
      );
      if (btn) {
        setTimeout(actualizarBotonReabrirSidebar, 40);
        setTimeout(actualizarBotonReabrirSidebar, 240);
      }
    }, true);


    (function instalarHoverEstacion() {
      try {
        const doc = parentWindow.document;
        let anillo = doc.getElementById("metar-station-hover-ring");
        if (!anillo) {
          anillo = doc.createElement("div");
          anillo.id = "metar-station-hover-ring";
          Object.assign(anillo.style, {
            position: "fixed",
            width: "24px",
            height: "24px",
            marginLeft: "-12px",
            marginTop: "-12px",
            borderRadius: "50%",
            border: "2px solid #38BDF8",
            background: "rgba(56, 189, 248, 0.16)",
            boxShadow: "0 0 14px rgba(56, 189, 248, 0.65)",
            pointerEvents: "none",
            zIndex: "900",
            opacity: "0",
            transform: "scale(0.65)",
            transition: "transform 130ms cubic-bezier(0.22, 1, 0.36, 1), opacity 130ms ease"
          });
          doc.body.appendChild(anillo);
        }
        let ultimoX = null, ultimoY = null;
        function tarjetasEmergentesActivas() {
          try {
            const etiquetas = Array.from(doc.querySelectorAll("label"));
            const etiqueta = etiquetas.find(el =>
              (el.innerText || el.textContent || "").replace(/\\s+/g, " ").trim()
                .includes("Mostrar tarjetas emergentes")
            );
            if (!etiqueta) return false;
            let control = etiqueta.control || etiqueta.querySelector('input[type="checkbox"]');
            if (!control) {
              const contenedor = etiqueta.closest('[data-testid="stCheckbox"], [data-testid="stToggle"], [role="switch"]');
              if (contenedor) control = contenedor.querySelector('input[type="checkbox"]');
            }
            return Boolean(control && control.checked);
          } catch (e) {
            return false;
          }
        }
        doc.addEventListener("pointermove", (ev) => {
          // El aro que acompaña al puntero solo se ilumina cuando las tarjetas
          // están activadas; apagado transmite que no hay interacción de tarjeta.
          if (!tarjetasEmergentesActivas()) {
            anillo.style.opacity = "0";
            anillo.style.transform = "scale(0.65)";
            return;
          }
          const chart = ev.target && ev.target.closest ? ev.target.closest('[data-testid="stDeckGlJsonChart"]') : null;
          if (!chart) {
            anillo.style.opacity = "0";
            anillo.style.transform = "scale(0.65)";
            return;
          }
          const tooltipDeck = doc.querySelector(".deck-tooltip");
          let tooltipVisible = false;
          if (tooltipDeck) {
            const stTip = parentWindow.getComputedStyle(tooltipDeck);
            tooltipVisible = (
              stTip.display !== "none" &&
              stTip.visibility !== "hidden" &&
              parseFloat(stTip.opacity || "1") > 0 &&
              Boolean(tooltipDeck.textContent && tooltipDeck.textContent.trim())
            );
          }
          // La tarjeta emergente de Deck.gl debe quedar visualmente limpia:
          // si aparece el tooltip/tarjeta, ocultamos el aro en lugar de competir
          // con su z-index (los contextos de apilamiento pueden ser distintos).
          if (tooltipVisible) {
            anillo.style.opacity = "0";
            anillo.style.transform = "scale(0.65)";
            return;
          }
          if (ultimoX !== ev.clientX || ultimoY !== ev.clientY) {
            ultimoX = ev.clientX;
            ultimoY = ev.clientY;
            anillo.style.left = ev.clientX + "px";
            anillo.style.top = ev.clientY + "px";
          }
          anillo.style.opacity = "1";
          anillo.style.transform = "scale(1.55)";
        }, { passive: true });
      } catch (e) {}
    })();
    pintarBotonActivo(variableActivaActual);
    setTimeout(() => pintarBotonActivo(variableActivaActual), 100);
    setTimeout(() => pintarBotonActivo(variableActivaActual), 350);
    actualizarBotonReabrirSidebar();
    listo();
  } catch (error) {
    listo();
  }
})();
</script>
</body></html>
"""


@st.cache_resource
def inicializar_componente_teclado():
    ruta_dir = os.path.join(
        os.path.dirname(os.path.abspath(__file__)), "_componente_teclado_metar_v21"
    )
    os.makedirs(ruta_dir, exist_ok=True)
    archivo_html = os.path.join(ruta_dir, "index.html")
    html_componente_actual = HTML_COMPONENTE_TECLADO.replace(
        "__PAISES_HUD_JSON__", json.dumps(list(PAISES_MAPA.keys()), ensure_ascii=False)
    )
    necesita_escritura = True
    if os.path.exists(archivo_html):
        try:
            with open(archivo_html, "r", encoding="utf-8") as f:
                if f.read() == html_componente_actual:
                    necesita_escritura = False
        except OSError:
            pass
    if necesita_escritura:
        with open(archivo_html, "w", encoding="utf-8") as f:
            f.write(html_componente_actual)
    return components.declare_component("capturar_tecla_temporal_metar_v21", path=ruta_dir)


# Configuración inicial de Streamlit
# Usa el mismo sol.svg que el visor cuando el recurso está disponible.
_directorio_programa = os.path.dirname(os.path.abspath(__file__))
_rutas_icono_pestana = (
    os.path.join(_directorio_programa, "icon_svg_fixed", "favicon.svg"),
    os.path.join(_directorio_programa, "favicon.svg"),
    os.path.join(_directorio_programa, "sol.svg"),
    os.path.join(_directorio_programa, "icon_svg_fixed", "sol.svg"),
    os.path.join(_directorio_programa, "icon_metar_fixed", "sol.svg"),
)
_icono_pestana = next(
    (ruta for ruta in _rutas_icono_pestana if os.path.isfile(ruta)),
    "☀️",
)
st.set_page_config(
    page_title="METAR Global",
    page_icon=_icono_pestana,
    layout="wide",
    initial_sidebar_state="expanded",
)


# Bienvenida inicial: overlay flotante sobre el visor sin rerun al cerrarlo.
PREF_BIENVENIDA_PATH = Path(__file__).resolve().parent / ".bienvenida_prefs_v2.json"


def _cargar_ocultar_bienvenida() -> bool:
    """Lee de disco si el usuario marcó no volver a mostrar el pop-up."""
    try:
        if PREF_BIENVENIDA_PATH.exists():
            data = json.loads(PREF_BIENVENIDA_PATH.read_text(encoding="utf-8"))
            return bool(data.get("ocultar_bienvenida", False))
    except Exception:
        pass
    return False


def _guardar_ocultar_bienvenida(ocultar: bool) -> None:
    """Guarda en disco la preferencia de no mostrar el pop-up."""
    try:
        PREF_BIENVENIDA_PATH.write_text(
            json.dumps({"ocultar_bienvenida": bool(ocultar)}, indent=2),
            encoding="utf-8",
        )
    except Exception:
        pass


cabecera_principal = st.empty()
panel_espera_principal = st.empty()

# Barra de carga discreta: acompaña la preparación real del visor y se retira
# cuando el mapa con datos meteorológicos ya está renderizado.
with panel_espera_principal.container():
    st.markdown(
        """<div style="font-size:13px;font-weight:700;color:#E2E8F0;margin:2px 0 5px;">
        🌍 Preparando METAR Global…</div>
        <div style="font-size:11px;color:#38BDF8;margin-bottom:7px;">
        Cargando estaciones, observaciones y capas del mapa</div>""",
        unsafe_allow_html=True,
    )
    barra_carga_visor = st.progress(5, text="Inicializando visor…")

# Centro inicial regional: se establece antes de dibujar el mapa de espera.
if "lat_centro" not in st.session_state:
    st.session_state["lat_centro"] = CANARIAS_CENTRO_LAT
    st.session_state["lon_centro"] = CANARIAS_CENTRO_LON
    st.session_state["zoom_mapa"] = CANARIAS_ZOOM_INICIAL

# Mapa base inmediato: se dibuja antes de abrir/consultar SQLite, cargar
# aeropuertos, construir GeoJSON o preparar las capas meteorológicas.
# El mismo placeholder y la misma key se actualizan después con el mapa real.
inicio_principal = st.empty()
try:
    deck_inicial = pdk.Deck(
        layers=[],
        initial_view_state=pdk.ViewState(
            latitude=float(st.session_state.get("lat_centro", CANARIAS_CENTRO_LAT)),
            longitude=float(st.session_state.get("lon_centro", CANARIAS_CENTRO_LON)),
            zoom=float(st.session_state.get("zoom_mapa", CANARIAS_ZOOM_INICIAL)),
            pitch=0,
            bearing=0,
        ),
        map_style="https://basemaps.cartocdn.com/gl/dark-matter-gl-style/style.json",
    )
    inicio_principal.pydeck_chart(
        deck_inicial,
        width="stretch",
        height=1000,
        key="mapa_paises_evento",
    )
except Exception:
    # Si el navegador no puede inicializar PyDeck todavía, al menos mantiene
    # una superficie de mapa oscura en vez de dejar toda la zona vacía.
    inicio_principal.markdown(
        """
        <div style="height:1000px;background:#101820;border:1px solid #303A49;
                    border-radius:10px;display:flex;align-items:center;
                    justify-content:center;color:#94A3B8;font:13px Arial,sans-serif;">
          Inicializando el mapa base…
        </div>
        """,
        unsafe_allow_html=True,
    )


def mostrar_bienvenida_inicial() -> None:
    """
    Muestra un pop-up HTML/JS flotante directamente en window.parent.document:
    - Permite ver debajo cómo se cargan la barra de progreso, la cabecera y el mapa en tiempo real.
    - Tanto «Entrar al programa» como «×» o pulsar fuera cierran el pop-up al instante en el navegador,
      sin provocar ningún st.rerun() ni recargar el mapa.
    """
    if "ocultar_bienvenida_permanente" not in st.session_state:
        st.session_state["ocultar_bienvenida_permanente"] = _cargar_ocultar_bienvenida()

    if "bienvenida_mostrada" not in st.session_state:
        st.session_state["bienvenida_mostrada"] = False

    if st.session_state["bienvenida_mostrada"] or st.session_state["ocultar_bienvenida_permanente"]:
        return

    # Marcamos ya en sesión para que futuros reruns de interacción (tiempo, variable, país)
    # no vuelvan a abrir la tarjeta.
    st.session_state["bienvenida_mostrada"] = True

    html_popup = """<!doctype html>
<html><head><meta charset="utf-8"><style>
html,body{margin:0;padding:0;width:1px;height:1px;overflow:hidden;background:transparent;}
</style></head><body><script>
(function () {
  const doc = window.parent.document;
  const STORAGE_KEY = "metar_global_ocultar_bienvenida_v2";

  try {
    if (window.parent.localStorage && window.parent.localStorage.getItem(STORAGE_KEY) === "1") {
      return;
    }
  } catch (e) {}

  if (doc.getElementById("metar-welcome-overlay")) return;

  const styleId = "metar-welcome-overlay-styles";
  if (!doc.getElementById(styleId)) {
    const st = doc.createElement("style");
    st.id = styleId;
    st.textContent = `
      #metar-welcome-overlay {
        position: fixed;
        inset: 0;
        z-index: 2147483500;
        display: flex;
        align-items: center;
        justify-content: center;
        padding: 16px;
        background: rgba(8, 12, 18, 0.34);
        backdrop-filter: blur(2px);
        -webkit-backdrop-filter: blur(2px);
        animation: metarWbFadeIn 180ms ease-out;
        font-family: system-ui, -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif;
      }
      @keyframes metarWbFadeIn {
        from { opacity: 0; transform: scale(0.985); }
        to   { opacity: 1; transform: scale(1); }
      }
      #metar-welcome-card {
        position: relative;
        width: min(860px, 95vw);
        max-height: 88vh;
        overflow-y: auto;
        background: linear-gradient(180deg, rgba(23, 28, 36, 0.96) 0%, rgba(16, 24, 32, 0.97) 100%);
        border: 1px solid rgba(56, 189, 248, 0.36);
        border-radius: 16px;
        box-shadow: 0 26px 70px rgba(0, 0, 0, 0.72), 0 0 0 1px rgba(15, 23, 42, 0.8);
        color: #E2E8F0;
        padding: 20px 22px 18px 22px;
        box-sizing: border-box;
      }
      .wb-top-bar {
        display: flex;
        align-items: flex-start;
        justify-content: space-between;
        gap: 12px;
        margin-bottom: 12px;
      }
      .wb-hero {
        flex: 1;
        background: linear-gradient(115deg, rgba(56, 189, 248, 0.14), rgba(30, 41, 59, 0.72));
        border: 1px solid rgba(56, 189, 248, 0.30);
        border-left: 3px solid #38BDF8;
        border-radius: 12px;
        padding: 14px 16px;
      }
      .wb-eyebrow {
        display: inline-flex;
        align-items: center;
        gap: 6px;
        font-size: 11px;
        font-weight: 800;
        letter-spacing: 0.08em;
        text-transform: uppercase;
        color: #38BDF8;
        margin-bottom: 4px;
      }
      .wb-live-dot {
        width: 7px;
        height: 7px;
        border-radius: 50%;
        background: #34D399;
        box-shadow: 0 0 8px rgba(52, 211, 153, 0.8);
        display: inline-block;
      }
      .wb-title {
        font-size: 20px;
        font-weight: 750;
        color: #F8FAFC;
        margin: 0 0 5px 0;
        line-height: 1.25;
      }
      .wb-sub {
        font-size: 13px;
        line-height: 1.5;
        color: #CBD5E1;
        margin: 0;
      }
      #metar-wb-close-x {
        background: #252C38;
        color: #CBD5E1;
        border: 1px solid #475569;
        border-radius: 9px;
        width: 34px;
        height: 34px;
        font-size: 18px;
        line-height: 1;
        cursor: pointer;
        display: inline-flex;
        align-items: center;
        justify-content: center;
        flex-shrink: 0;
        transition: all 0.14s ease;
      }
      #metar-wb-close-x:hover {
        background: #334155;
        border-color: #38BDF8;
        color: #FFFFFF;
      }
      .wb-grid {
        display: grid;
        grid-template-columns: repeat(2, minmax(0, 1fr));
        gap: 10px;
        margin-bottom: 14px;
      }
      @media (max-width: 680px) {
        .wb-grid { grid-template-columns: 1fr; }
      }
      .wb-card {
        background: rgba(30, 36, 46, 0.90);
        border: 1px solid #334155;
        border-radius: 11px;
        padding: 12px 14px;
      }
      .wb-card-title {
        display: flex;
        align-items: center;
        gap: 8px;
        font-size: 13px;
        font-weight: 750;
        color: #F1F5F9;
        margin-bottom: 6px;
      }
      .wb-mark {
        width: 7px;
        height: 7px;
        border-radius: 50%;
        background: #38BDF8;
        box-shadow: 0 0 8px rgba(56, 189, 248, 0.55);
        flex: 0 0 7px;
      }
      .wb-card-text {
        font-size: 12px;
        line-height: 1.48;
        color: #B6C2D1;
        margin: 0;
      }
      .wb-chips {
        display: flex;
        flex-wrap: wrap;
        gap: 6px;
        margin-top: 8px;
      }
      .wb-chip {
        display: inline-flex;
        align-items: center;
        gap: 5px;
        font-size: 11px;
        color: #E2E8F0;
        background: #252C38;
        border: 1px solid #3B4758;
        border-radius: 7px;
        padding: 3px 8px;
      }
      .wb-key {
        font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
        font-size: 10px;
        font-weight: 800;
        color: #7DD3FC;
        background: rgba(56, 189, 248, 0.15);
        border: 1px solid rgba(56, 189, 248, 0.28);
        border-radius: 4px;
        padding: 1px 5px;
      }
      .wb-keys-grid {
        display: grid;
        grid-template-columns: repeat(2, minmax(0, 1fr));
        gap: 6px 10px;
        font-size: 11.5px;
        color: #CBD5E1;
        margin-top: 7px;
      }
      .wb-footer {
        display: flex;
        align-items: center;
        justify-content: space-between;
        flex-wrap: wrap;
        gap: 12px;
        padding-top: 12px;
        border-top: 1px solid #2B3442;
      }
      .wb-check-label {
        display: inline-flex;
        align-items: center;
        gap: 8px;
        font-size: 12.5px;
        color: #CBD5E1;
        cursor: pointer;
        user-select: none;
      }
      .wb-check-label input {
        width: 15px;
        height: 15px;
        accent-color: #38BDF8;
        cursor: pointer;
      }
      .wb-actions {
        display: flex;
        align-items: center;
        gap: 12px;
        margin-left: auto;
      }
      .wb-status-note {
        font-size: 11.5px;
        color: #94A3B8;
      }
      #metar-wb-enter-btn {
        background: linear-gradient(135deg, #0E7490 0%, #0284C7 100%);
        border: 1px solid rgba(125, 211, 252, 0.65);
        color: #F8FAFC;
        border-radius: 9px;
        padding: 9px 18px;
        font-size: 13.5px;
        font-weight: 700;
        cursor: pointer;
        box-shadow: 0 4px 16px rgba(2, 132, 199, 0.32);
        transition: transform 0.12s ease, filter 0.12s ease, box-shadow 0.12s ease;
      }
      #metar-wb-enter-btn:hover {
        filter: brightness(1.1);
        box-shadow: 0 6px 20px rgba(56, 189, 248, 0.42);
        transform: translateY(-1px);
      }
      #metar-wb-enter-btn:active {
        transform: translateY(0);
      }
    `;
    doc.head.appendChild(st);
  }

  const overlay = doc.createElement("div");
  overlay.id = "metar-welcome-overlay";
  overlay.innerHTML = `
    <div id="metar-welcome-card" role="dialog" aria-modal="true" aria-labelledby="metar-wb-title">
      <div class="wb-top-bar">
        <div class="wb-hero">
          <div class="wb-eyebrow"><span class="wb-live-dot"></span> METAR Global · Visor Meteorológico</div>
          <h2 class="wb-title" id="metar-wb-title">Observaciones METAR mundiales y radar de precipitación</h2>
          <p class="wb-sub">
            El mapa y las estaciones se están cargando en segundo plano justo debajo de esta ventana.
            Consulta las últimas <b>36 horas</b> en intervalos de <b>30 minutos</b> y superpón el radar en vivo.
          </p>
        </div>
        <button type="button" id="metar-wb-close-x" title="Cerrar guía" aria-label="Cerrar guía">&times;</button>
      </div>

      <div class="wb-grid">
        <div class="wb-card">
          <div class="wb-card-title"><span class="wb-mark"></span>🔎 Buscador global y HUD flotante</div>
          <p class="wb-card-text">
            Localiza cualquier estación por código <b>OACI</b>, ciudad, aeropuerto, país o región.
            Si colapsas el panel lateral, aparece un <b>HUD flotante</b> con selector rápido de país, línea temporal y leyenda.
          </p>
        </div>

        <div class="wb-card">
          <div class="wb-card-title"><span class="wb-mark"></span>🌡️ Variables y atajos directos</div>
          <p class="wb-card-text">Alterna la capa meteorológica con un clic o pulsando su letra:</p>
          <div class="wb-chips">
            <span class="wb-chip"><span class="wb-key">S</span> Símbolos</span>
            <span class="wb-chip"><span class="wb-key">T</span> Temperatura</span>
            <span class="wb-chip"><span class="wb-key">D</span> Temp 24h</span>
            <span class="wb-chip"><span class="wb-key">P</span> Presión</span>
            <span class="wb-chip"><span class="wb-key">V</span> Visibilidad</span>
            <span class="wb-chip"><span class="wb-key">H</span> Humedad</span>
            <span class="wb-chip"><span class="wb-key">W</span> Viento</span>
          </div>
        </div>

        <div class="wb-card">
          <div class="wb-card-title"><span class="wb-mark"></span>🛰️ Tarjetas de estación (36 h) y Radar</div>
          <p class="wb-card-text">
            Activa <b>Mostrar tarjetas emergentes</b> para inspeccionar cada estación al pasar el cursor:
            gráfica evolutiva de 36 h, rachas de viento, QNH y mensaje <b>METAR original</b>.
            El radar RainViewer muestra las últimas <b>2 horas</b> con reproducción en bucle.
          </p>
        </div>

        <div class="wb-card">
          <div class="wb-card-title"><span class="wb-mark"></span>⌨️ Navegación temporal rápida</div>
          <p class="wb-card-text">Muévete por los intervalos de 30 min o cambia de variable sin usar el ratón:</p>
          <div class="wb-keys-grid">
            <span><span class="wb-key">←</span> / <span class="wb-key">4</span> −30 min</span>
            <span><span class="wb-key">→</span> / <span class="wb-key">6</span> +30 min</span>
            <span><span class="wb-key">↑</span> / <span class="wb-key">↓</span> Variable anterior/sig.</span>
            <span><span class="wb-key">5</span> Volver al último dato</span>
          </div>
        </div>
      </div>

      <div class="wb-footer">
        <label class="wb-check-label">
          <input type="checkbox" id="metar-wb-no-mostrar" />
          <span>No volver a mostrar esta guía al iniciar</span>
        </label>
        <div class="wb-actions">
          <span class="wb-status-note"></span>
          <button type="button" id="metar-wb-enter-btn">🗺️ Entrar en el programa</button>
        </div>
      </div>
    </div>
  `;

  doc.body.appendChild(overlay);

  const chkNoMostrar = doc.getElementById("metar-wb-no-mostrar");
  const btnEntrar = doc.getElementById("metar-wb-enter-btn");
  const btnCerrarX = doc.getElementById("metar-wb-close-x");

  function cerrarPopupSinRerun() {
    if (chkNoMostrar && chkNoMostrar.checked) {
      try {
        if (window.parent.localStorage) {
          window.parent.localStorage.setItem(STORAGE_KEY, "1");
        }
      } catch (e) {}
    }
    window.parent.removeEventListener("keydown", manejarEscape, true);
    if (overlay && overlay.parentNode) {
      overlay.parentNode.removeChild(overlay);
    }
  }

  function manejarEscape(ev) {
    if (ev.key === "Escape") {
      ev.preventDefault();
      ev.stopPropagation();
      cerrarPopupSinRerun();
    }
  }

  if (btnEntrar) btnEntrar.addEventListener("click", cerrarPopupSinRerun);
  if (btnCerrarX) btnCerrarX.addEventListener("click", cerrarPopupSinRerun);
  overlay.addEventListener("click", function (ev) {
    if (ev.target === overlay) cerrarPopupSinRerun();
  });
  window.parent.addEventListener("keydown", manejarEscape, true);
})();
</script></body></html>"""

    components.html(html_popup, height=1, width=1, scrolling=False)


# Abrimos el pop-up flotante nada más pintar la barra de carga y el mapa base.
# Así el usuario ve debajo cómo progresa la carga real y puede cerrarlo al instante sin rerun.
mostrar_bienvenida_inicial()


# Los paneles laterales se crean únicamente en su versión funcional,
# cuando ya están disponibles los datos que necesitan. No se dibujan
# esqueletos HTML provisionales que luego dupliquen los controles reales.

# ---------------------------------------------------------------------------
# 1. BASE DE AEROPUERTOS
# ---------------------------------------------------------------------------
@st.cache_resource
def asegurar_base_datos():
    necesita_descarga = not os.path.exists("aeropuertos_mundo.csv")
    if not necesita_descarga:
        try:
            df_existente = pd.read_csv(
                "aeropuertos_mundo.csv",
                usecols=["ident", "country", "municipality", "type"],
            )
            if len(df_existente) < 12000:
                necesita_descarga = True
        except Exception:
            necesita_descarga = True

    if necesita_descarga:
        url = "https://raw.githubusercontent.com/davidmegginson/ourairports-data/main/airports.csv"
        try:
            response = requests.get(url, timeout=20)
            if response.status_code == 200:
                df = pd.read_csv(io.StringIO(response.text))
                df_filtrado = df[
                    df["type"].isin(["large_airport", "medium_airport", "small_airport"])
                    & df["ident"].notna()
                    & (df["ident"].str.len() == 4)
                    & (df["ident"].str.match(r"^[A-Z]{4}$", na=False))
                ].copy()
                columnas_catalogo = [
                    "ident", "name", "latitude_deg", "longitude_deg", "iso_country"
                ]
                if "municipality" in df_filtrado.columns:
                    columnas_catalogo.append("municipality")
                if "type" in df_filtrado.columns:
                    columnas_catalogo.append("type")
                df_final = df_filtrado[columnas_catalogo].copy()
                df_final = df_final.rename(columns={"iso_country": "country"})
                if "municipality" not in df_final.columns:
                    df_final["municipality"] = ""
                if "type" not in df_final.columns:
                    df_final["type"] = ""
                df_final.to_csv("aeropuertos_mundo.csv", index=False, encoding="utf-8")
        except Exception as e:
            st.error(f"Error al descargar la base de datos automática: {e}")


asegurar_base_datos()
barra_carga_visor.progress(20, text="Base de aeropuertos preparada…")


@st.cache_data
def cargar_aeropuertos_mundo():
    if os.path.exists("aeropuertos_mundo.csv"):
        try:
            df = pd.read_csv("aeropuertos_mundo.csv", keep_default_na=False)
            for columna in ("municipality", "type"):
                if columna not in df.columns:
                    df[columna] = ""
            return df
        except Exception:
            return None
    return None


# ---------------------------------------------------------------------------
# 2. ICONOS METEOROLÓGICOS Y CACHÉ DE NODOS SVG / GEOMETRÍAS EN RAM
# ---------------------------------------------------------------------------
@st.cache_resource
def obtener_cache_renderizado_ram():
    """Caché persistente en RAM del servidor para nodos SVG, geometrías de viento, sparklines y payload JSON."""
    return {
        "svg_data_uri": {},
        "flechas_viento": {},
        "icon_data": {},
        # Metadatos de estación reutilizados entre todos los instantes.
        "estaciones_estables": {},
        # Solo datos dependientes del METAR/instante; no duplica nombre ni coordenadas.
        "nodos_estacion": {},
        "sparklines_24h": {},
    }


@st.cache_data(show_spinner=False)
def obtener_icono_base64(nombre_archivo):
    """Carga el SVG local; si falta el archivo, usa el interrogante rojo de diagnóstico."""
    carpeta_iconos = os.path.join(os.path.dirname(os.path.abspath(__file__)), "icon_svg_fixed")
    ruta = os.path.join(carpeta_iconos, nombre_archivo)
    if not os.path.isfile(ruta):
        ruta = os.path.join(carpeta_iconos, "interrogante_rojo.svg")
    if os.path.isfile(ruta):
        try:
            with open(ruta, "rb") as archivo_svg:
                contenido = archivo_svg.read().lstrip(b"\xef\xbb\xbf")
            encoded = base64.b64encode(contenido).decode("ascii")
            return f"data:image/svg+xml;base64,{encoded}"
        except OSError:
            pass
    svg_interrogante = (
        '<svg xmlns="http://www.w3.org/2000/svg" width="100" height="100" viewBox="0 0 64 64">'
        '<circle cx="32" cy="32" r="25" fill="#FFFFFF" stroke="#777777" stroke-width="3"/>'
        '<path d="M23 23.5c.8-6.3 5.1-9.8 11.2-9.8 6.3 0 10.7 3.9 10.7 9.6 0 4.7-2.8 7.2-7.1 10.2-3.7 2.6-5.1 4.4-5.1 8.2" fill="none" stroke="#D62828" stroke-width="5" stroke-linecap="round"/>'
        '<circle cx="32.6" cy="49.5" r="2.9" fill="#D62828"/></svg>'
    ).encode("utf-8")
    return "data:image/svg+xml;base64," + base64.b64encode(svg_interrogante).decode("ascii")


def obtener_icon_data_cacheado(nombre_archivo):
    """Devuelve el diccionario icon_data reutilizando la misma referencia en RAM por icono SVG."""
    cache_ram = obtener_cache_renderizado_ram()
    clave = nombre_archivo or "unknown.svg"
    icon_obj = cache_ram["icon_data"].get(clave)
    if icon_obj is None:
        uri = cache_ram["svg_data_uri"].get(clave)
        if uri is None:
            uri = obtener_icono_base64(clave)
            cache_ram["svg_data_uri"][clave] = uri
        icon_obj = {
            "url": uri,
            "width": 100,
            "height": 100,
            "anchorY": 50,
        }
        cache_ram["icon_data"][clave] = icon_obj
    return icon_obj


def redondear_a_30_minutos(dt):
    epoch = datetime(2000, 1, 1, tzinfo=timezone.utc)
    delta = dt - epoch
    total_minutos = round(delta.total_seconds() / 60 / 30) * 30
    return epoch + timedelta(minutes=total_minutos)


# ---------------------------------------------------------------------------
# 3. ESCALAS DE COLORES, GEOMETRÍA, UMBRALES Y SPARKLINES 24H
# ---------------------------------------------------------------------------
def obtener_color_temperatura(temp_num):
    if temp_num is None or pd.isna(temp_num):
        return [150, 150, 150, 220]
    t = max(-20.0, min(40.0, float(temp_num)))
    paradas = [
        (-20, [147, 112, 219, 220]),
        (-10, [100, 149, 237, 220]),
        (0, [0, 191, 255, 220]),
        (10, [50, 205, 50, 220]),
        (20, [255, 215, 0, 220]),
        (35, [255, 127, 80, 220]),
        (40, [220, 20, 60, 220]),
    ]
    for i in range(len(paradas) - 1):
        t1, c1 = paradas[i]
        t2, c2 = paradas[i + 1]
        if t1 <= t <= t2:
            factor = (t - t1) / (t2 - t1) if t2 != t1 else 0
            return [int(c1[j] + factor * (c2[j] - c1[j])) for j in range(3)] + [220]
    return [150, 150, 150, 220]


def obtener_color_cambio(diff_num):
    if diff_num is None or pd.isna(diff_num):
        return None
    d = max(-15.0, min(15.0, float(diff_num)))
    paradas = [
        (-15, [0, 0, 255, 220]),
        (-7.5, [135, 206, 250, 220]),
        (0, [255, 255, 255, 220]),
        (7.5, [255, 165, 0, 220]),
        (15, [255, 0, 0, 220]),
    ]
    for i in range(len(paradas) - 1):
        t1, c1 = paradas[i]
        t2, c2 = paradas[i + 1]
        if t1 <= d <= t2:
            factor = (d - t1) / (t2 - t1) if t2 != t1 else 0
            return [int(c1[j] + factor * (c2[j] - c1[j])) for j in range(3)] + [220]
    return [150, 150, 150, 220]


def obtener_color_presion(pres_num):
    if pres_num is None or pd.isna(pres_num):
        return None
    p = max(980.0, min(1040.0, float(pres_num)))
    paradas = [
        (998, [0, 0, 255, 220]),
        (1013, [255, 255, 255, 220]),
        (1028, [255, 0, 0, 220]),
    ]
    for i in range(len(paradas) - 1):
        t1, c1 = paradas[i]
        t2, c2 = paradas[i + 1]
        if t1 <= p <= t2:
            factor = (p - t1) / (t2 - t1) if t2 != t1 else 0
            return [int(c1[j] + factor * (c2[j] - c1[j])) for j in range(3)] + [220]
    return [0, 0, 255, 220] if p < 998 else [255, 0, 0, 220]


def obtener_color_visibilidad(vis_km):
    """Color discreto de visibilidad, coherente con la colorbar del visor."""
    if vis_km is None or pd.isna(vis_km):
        return None
    try:
        v = float(vis_km)
    except (TypeError, ValueError):
        return None

    # Intervalos: <1, 1–2, 2–4, 4–6, 6–8 y >=8 km.
    if v < 1.0:
        rgb = (153, 27, 27)       # rojo fuerte #991B1B
    elif v < 2.0:
        rgb = (239, 68, 68)      # rojo suave #EF4444
    elif v < 4.0:
        rgb = (249, 115, 22)     # naranja #F97316
    elif v < 6.0:
        rgb = (234, 179, 8)      # amarillo #EAB308
    elif v < 8.0:
        rgb = (22, 163, 74)      # verde #16A34A
    else:
        rgb = (14, 165, 233)     # azul #0EA5E9
    return [*rgb, 220]


def obtener_color_humedad(hr):
    if hr is None or pd.isna(hr):
        return None
    h = max(0.0, min(100.0, float(hr)))
    paradas = [
        (0.0, [220, 35, 35, 220]),
        (25.0, [245, 125, 35, 220]),
        (50.0, [245, 210, 45, 220]),
        (70.0, [70, 185, 95, 220]),
        (85.0, [45, 170, 205, 220]),
        (100.0, [20, 55, 180, 220]),
    ]
    for i in range(len(paradas) - 1):
        h1, c1 = paradas[i]
        h2, c2 = paradas[i + 1]
        if h1 <= h <= h2:
            factor = (h - h1) / (h2 - h1)
            return [int(c1[j] + factor * (c2[j] - c1[j])) for j in range(3)] + [220]
    return [35, 95, 220, 220]


def obtener_color_viento(velocidad):
    if velocidad is None or pd.isna(velocidad):
        return [140, 140, 140, 220]
    v = max(0, float(velocidad))
    if math.isclose(v, 0.0, rel_tol=0.0, abs_tol=1e-9):
        return [245, 245, 245, 255]
    if v < 5:
        return [80, 180, 235, 235]
    elif v < 10:
        return [0, 190, 200, 235]
    elif v < 15:
        return [40, 190, 100, 235]
    elif v < 20:
        return [245, 190, 35, 245]
    elif v < 25:
        return [242, 140, 40, 245]
    return [220, 45, 45, 245]


def _es_numero_valido(val):
    if val is None or isinstance(val, bool):
        return False
    try:
        f = float(val)
        return math.isfinite(f)
    except (TypeError, ValueError):
        return False


def evaluar_umbrales_estacion(temp_actual, cambio_24h, pres_actual, vis_actual, humedad_actual, viento_vel, viento_racha, hay_fenomeno):
    """Evalúa umbrales operativos rápidos para el mapa y la tarjeta sin saturar la interfaz."""
    alerta_temp = _es_numero_valido(temp_actual) and (float(temp_actual) >= 38.0 or float(temp_actual) <= -15.0)
    alerta_cambio = _es_numero_valido(cambio_24h) and abs(float(cambio_24h)) >= 8.0
    alerta_pres = _es_numero_valido(pres_actual) and (float(pres_actual) <= 998.0 or float(pres_actual) >= 1030.0)
    alerta_vis = _es_numero_valido(vis_actual) and float(vis_actual) <= 3.0
    alerta_hum = _es_numero_valido(humedad_actual) and float(humedad_actual) >= 95.0
    racha_o_viento = 0.0
    if _es_numero_valido(viento_racha):
        racha_o_viento = max(racha_o_viento, float(viento_racha))
    if _es_numero_valido(viento_vel):
        racha_o_viento = max(racha_o_viento, float(viento_vel))
    alerta_viento = racha_o_viento >= 25.0

    estilo_alerta_badge = "background:rgba(248,113,113,0.18);border:1px solid rgba(248,113,113,0.55);color:#FCA5A5;"
    estilo_aviso_badge = "background:rgba(251,191,36,0.16);border:1px solid rgba(251,191,36,0.48);color:#FDE68A;"
    estilo_normal_temp = "background:rgba(245,158,11,0.18);border:1px solid rgba(245,158,11,0.45);color:#FBBF24;"
    estilo_normal_hum = "background:rgba(56,189,248,0.18);border:1px solid rgba(56,189,248,0.45);color:#7DD3FC;"
    estilo_normal_texto = "color:#F1F5F9;"
    estilo_resalte_texto = "color:#FCA5A5;font-weight:700;"

    return {
        "badge_temp_style": estilo_alerta_badge if alerta_temp else estilo_normal_temp,
        "badge_hum_style": estilo_normal_hum,
        "pres_style": estilo_resalte_texto if alerta_pres else estilo_normal_texto,
        "vis_style": estilo_resalte_texto if alerta_vis else estilo_normal_texto,
        "cambio_style": estilo_resalte_texto if alerta_cambio else estilo_normal_texto,
        "viento_style": estilo_resalte_texto if alerta_viento else estilo_normal_texto,
        "racha_style": estilo_resalte_texto if (_es_numero_valido(viento_racha) and float(viento_racha) >= 25.0) else estilo_normal_texto,
    }


def construir_datos_sparkline_24h(registros_estacion, dt_referencia, variable_activa):
    """Serie fija de 36 h hasta ahora, con cursor rojo en el tiempo seleccionado."""
    var_key = variable_activa if variable_activa in ("Temperatura", "Temp 24h", "Presión", "Visibilidad", "Humedad", "Viento") else "Temperatura"
    vacio_default = {
        "spark_titulo": f"SERIE 36 H · {var_key.upper()}" + (" (hPa)" if var_key == "Presión" else ""),
        "spark_rango": "",
        "spark_poly_pts": "",
        "spark_area_pts": "",
        "spark_symbol_marks": "",
        "spark_stroke": "#FBBF24",
        "spark_fill": "rgba(251,191,36,0.16)",
        "spark_ultimo_x": 0.0,
        "spark_ultimo_y": 0.0,
        "spark_cursor_x": 0.0,
        "spark_cursor_y": 0.0,
        "spark_cursor_display": "none",
        "spark_svg_display": "none",
        "spark_vacio_display": "block",
        "spark_vacio_texto": f"{var_key} 36 h: sin historial suficiente",
        "spark_eje_y": "",
        "spark_eje_x": "",
        "spark_y_max": "—",
        "spark_y_mid": "—",
        "spark_y_min": "—",
        "spark_plot_x0": "43",
        "spark_y_label_x": "39",
        "spark_grid_x1": "101.5",
        "spark_grid_x2": "160",
        "spark_grid_x3": "218.5",
        "spark_grid_x4": "277",
        "spark_xaxis_padding": "49px",
        "spark_hora_ref": "",
    }
    if not registros_estacion or dt_referencia is None:
        return vacio_default

    campo_map = {
        "Temperatura": ("temp", "°C", "#FBBF24", "rgba(251,191,36,0.16)", 0),
        "Temp 24h": ("temp", "°C", "#38BDF8", "rgba(56,189,248,0.16)", 1),
        "Presión": ("pres", "hPa", "#A78BFA", "rgba(167,139,250,0.16)", 0),
        "Visibilidad": ("vis", "km", "#34D399", "rgba(52,211,153,0.16)", 1),
        "Humedad": ("humedad", "%", "#7DD3FC", "rgba(125,211,252,0.16)", 0),
        "Viento": ("viento_vel", "kt", "#FB923C", "rgba(251,146,60,0.16)", 0),
    }
    campo, unidad, trazo_hex, area_rgba, decimales = campo_map[var_key]

    def formato(v):
        return f"{v:.{decimales}f}"


    # Normaliza todas las fechas a UTC.
    if dt_referencia.tzinfo is None:
        dt_referencia = dt_referencia.replace(tzinfo=timezone.utc)
    else:
        dt_referencia = dt_referencia.astimezone(timezone.utc)
    ahora = datetime.now(timezone.utc)
    inicio_36h = ahora - timedelta(hours=36)

    firma_serie = tuple(
        (
            r.get("dt").isoformat() if r.get("dt") else "",
            str(r.get(campo)),
        )
        for r in registros_estacion
    )
    clave = (
        firma_serie,
        dt_referencia.isoformat(),
        var_key,
        ahora.strftime("%Y%m%d%H"),
    )
    cache_spark = obtener_cache_renderizado_ram()["sparklines_24h"]
    if clave in cache_spark and isinstance(cache_spark[clave], dict):
        return cache_spark[clave]
    if clave in cache_spark:
        cache_spark.pop(clave, None)

    puntos = []
    for registro in registros_estacion:
        dt_r = registro.get("dt")
        valor = registro.get(campo)
        if dt_r is None:
            continue
        if dt_r.tzinfo is None:
            dt_r = dt_r.replace(tzinfo=timezone.utc)
        else:
            dt_r = dt_r.astimezone(timezone.utc)
        if dt_r < inicio_36h or dt_r > ahora or not _es_numero_valido(valor):
            continue
        valor_num = float(valor)
        if math.isfinite(valor_num):
            puntos.append((dt_r, valor_num))
    puntos.sort(key=lambda punto: punto[0])

    # Quita duplicados de timestamp, conservando la última observación válida.
    puntos_unicos = {}
    for fecha, valor in puntos:
        puntos_unicos[fecha] = valor
    puntos = sorted(puntos_unicos.items(), key=lambda punto: punto[0])

    if len(puntos) < 2:
        # En la tarjeta «Símbolos» puede haber una sola temperatura válida
        # dentro de las 36 h. No descartamos entonces toda la gráfica: duplicar
        # ese punto permite calcular la escala y colocar los iconos METAR.
        if variable_activa == "Símbolos" and len(puntos) == 1:
            fecha_unica, valor_unico = puntos[0]
            puntos = [(fecha_unica, valor_unico),
                      (min(ahora, fecha_unica + timedelta(seconds=1)), valor_unico)]
        else:
            res_vacio = dict(vacio_default)
            res_vacio["spark_vacio_texto"] = f"{var_key} 36 h: se necesitan al menos dos observaciones válidas"
            cache_spark[clave] = res_vacio
            return res_vacio

    if len(puntos) > 100:
        indices = sorted(set(round(i * (len(puntos) - 1) / 99) for i in range(100)))
        puntos = [puntos[i] for i in indices]

    valores = [valor for _, valor in puntos if math.isfinite(valor)]
    if not valores:
        return vacio_default
    v_min, v_max = min(valores), max(valores)
    if abs(v_max - v_min) < 1e-9:
        margen = max(1.0, abs(v_max) * 0.03)
        escala_min, escala_max = v_min - margen, v_max + margen
    else:
        margen = (v_max - v_min) * 0.12
        escala_min, escala_max = v_min - margen, v_max + margen

    # Estima el ancho real de las etiquetas del eje Y y reserva el margen
    # necesario. El límite superior evita que el gráfico se quede sin área útil.
    unidad_eje = "" if var_key == "Presión" else f" {unidad}"
    etiquetas_y = [f"{formato(v_max)}{unidad_eje}",
                   f"{formato((v_min + v_max) / 2.0)}{unidad_eje}",
                   f"{formato(v_min)}{unidad_eje}"]
    # Usa el ancho estimado de la etiqueta real para TODAS las variables.
    # El margen mínimo es pequeño y común; ya no reservamos 43 px por defecto
    # para temperatura, humedad, viento o visibilidad.
    ancho_etiqueta = max(len(etiqueta) for etiqueta in etiquetas_y) * 4.35
    margen_eje = max(26.0, min(94.0, ancho_etiqueta + 8.0))
    x0, x1 = margen_eje, 277.0
    y0, y1 = 4.0, 56.0
    ancho, alto = x1 - x0, y1 - y0
    span_seg = 36.0 * 3600.0

    def x_de_fecha(fecha):
        frac = (fecha - inicio_36h).total_seconds() / span_seg
        return x0 + max(0.0, min(1.0, frac)) * ancho

    def y_de_valor(valor):
        norm = (valor - escala_min) / (escala_max - escala_min)
        norm = max(0.0, min(1.0, norm))
        return y1 - norm * alto

    coords = [(round(x_de_fecha(fecha), 1), round(y_de_valor(valor), 1)) for fecha, valor in puntos]
    poly_pts = " ".join(f"{x},{y}" for x, y in coords)
    area_pts = f"{coords[0][0]},{y1} " + poly_pts + f" {coords[-1][0]},{y1}"
    ultimo_x, ultimo_y = coords[-1]

    # Mini símbolos sobre la gráfica: desactivados deliberadamente.
    # Se conserva la clave vacía para no alterar el esquema de datos de la tarjeta.
    spark_symbol_marks = ""

    # Interpola el valor de la serie en el instante seleccionado para situar
    # el cursor rojo exactamente donde cruza la curva.
    cursor_valor = None
    if puntos[0][0] <= dt_referencia <= puntos[-1][0]:
        for (t0, v0), (t1, v1) in zip(puntos, puntos[1:]):
            if t0 <= dt_referencia <= t1:
                if t1 == t0:
                    cursor_valor = v1
                else:
                    proporcion = (dt_referencia - t0).total_seconds() / (t1 - t0).total_seconds()
                    cursor_valor = v0 + (v1 - v0) * proporcion
                break
        if cursor_valor is None and dt_referencia == puntos[-1][0]:
            cursor_valor = puntos[-1][1]

    # Si el instante seleccionado queda fuera del último METAR disponible de
    # esta estación, mantenemos el cursor usando el último valor conocido
    # (o el primero si la estación aún no tenía observaciones).
    if cursor_valor is None and inicio_36h <= dt_referencia <= ahora:
        if dt_referencia < puntos[0][0]:
            cursor_valor = puntos[0][1]
        elif dt_referencia > puntos[-1][0]:
            cursor_valor = puntos[-1][1]

    y_max_label, y_mid_label, y_min_label = etiquetas_y
    # Distribuye las cinco divisiones temporales dentro del ancho útil restante.
    plot_ancho = x1 - x0
    grid_x1 = x0 + plot_ancho * 0.25
    grid_x2 = x0 + plot_ancho * 0.50
    grid_x3 = x0 + plot_ancho * 0.75
    grid_x4 = x1
    xaxis_padding = f"{x0 + 6.0:.1f}px"

    cursor_x = round(x_de_fecha(dt_referencia), 1)
    cursor_y = round(y_de_valor(cursor_valor), 1) if cursor_valor is not None else 0.0
    cursor_display = "block" if cursor_valor is not None else "none"

    hora_ref = dt_referencia.strftime("%d/%m %H:%M UTC")
    res = {
        "spark_titulo": f"SERIE 36 H · {var_key.upper()}" + (" (hPa)" if var_key == "Presión" else ""),
        "spark_rango": f"mín {formato(v_min)} · máx {formato(v_max)}" + ("" if var_key == "Presión" else f" {unidad}"),
        "spark_poly_pts": poly_pts,
        "spark_area_pts": area_pts,
        "spark_symbol_marks": spark_symbol_marks,
        "spark_stroke": trazo_hex,
        "spark_fill": area_rgba,
        "spark_ultimo_x": ultimo_x,
        "spark_ultimo_y": ultimo_y,
        "spark_cursor_x": cursor_x,
        "spark_cursor_y": cursor_y,
        "spark_cursor_display": cursor_display,
        "spark_svg_display": "block",
        "spark_vacio_display": "none",
        "spark_vacio_texto": "",
        "spark_eje_y": "",
        "spark_eje_x": "",
        "spark_y_max": y_max_label,
        "spark_y_mid": y_mid_label,
        "spark_y_min": y_min_label,
        "spark_plot_x0": f"{x0:.1f}",
        "spark_y_label_x": f"{x0 - 4.0:.1f}",
        "spark_grid_x1": f"{grid_x1:.1f}",
        "spark_grid_x2": f"{grid_x2:.1f}",
        "spark_grid_x3": f"{grid_x3:.1f}",
        "spark_grid_x4": f"{grid_x4:.1f}",
        "spark_xaxis_padding": xaxis_padding,
        "spark_hora_ref": hora_ref,
    }
    cache_spark[clave] = res
    return res


def crear_geometria_flecha_viento(lat, lon, direccion, velocidad, oaci=None):
    if isinstance(direccion, bool) or direccion is None:
        return None
    try:
        direccion_num = float(direccion)
        velocidad_num = float(velocidad)
        if not math.isfinite(direccion_num) or not math.isfinite(velocidad_num):
            return None
        if velocidad_num <= 0:
            return None
        direccion = int(round(direccion_num)) % 360
        vel_bucket = min(int(round(velocidad_num)), 60)
    except (TypeError, ValueError, OverflowError):
        return None

    cache_flechas = obtener_cache_renderizado_ram()["flechas_viento"]
    clave_geom = (oaci, round(float(lat), 5), round(float(lon), 5), direccion, vel_bucket)
    if clave_geom in cache_flechas:
        return cache_flechas[clave_geom]

    rumbo = math.radians((direccion + 180) % 360)
    este = math.sin(rumbo)
    norte = math.cos(rumbo)
    perpendicular_este = math.cos(rumbo)
    perpendicular_norte = -math.sin(rumbo)

    metros_por_grado_lat = 110540
    metros_por_grado_lon = max(1, 111320 * math.cos(math.radians(lat)))

    def desplazar(este_m, norte_m):
        return [
            lon + este_m / metros_por_grado_lon,
            lat + norte_m / metros_por_grado_lat,
        ]

    longitud_m = 35000 + min(float(vel_bucket), 50) * 500
    largo_cabeza = min(9000, longitud_m * 0.25)
    ancho_cabeza = largo_cabeza * 0.55

    inicio = [lon, lat]
    punta = desplazar(este * longitud_m, norte * longitud_m)
    base_cabeza = longitud_m - largo_cabeza
    ala_izquierda = desplazar(
        este * base_cabeza + perpendicular_este * ancho_cabeza,
        norte * base_cabeza + perpendicular_norte * ancho_cabeza,
    )
    ala_derecha = desplazar(
        este * base_cabeza - perpendicular_este * ancho_cabeza,
        norte * base_cabeza - perpendicular_norte * ancho_cabeza,
    )
    trazos = [
        [inicio, punta],
        [punta, ala_izquierda],
        [punta, ala_derecha],
    ]
    cache_flechas[clave_geom] = trazos
    return trazos


def _datetime_utc(valor):
    """Convierte ISO-8601 SQLite a datetime UTC aware."""
    if not valor:
        return None
    try:
        dt = datetime.fromisoformat(str(valor).replace("Z", "+00:00"))
        return dt.replace(tzinfo=timezone.utc) if dt.tzinfo is None else dt.astimezone(timezone.utc)
    except (TypeError, ValueError):
        return None


def _json_lista(valor):
    try:
        resultado = json.loads(valor) if valor else []
        return resultado if isinstance(resultado, list) else []
    except (TypeError, ValueError, json.JSONDecodeError):
        return []


# ---------------------------------------------------------------------------
# 4. GESTIÓN DE ÍNDICES SQLITE (WAL + ÍNDICES COMPUESTOS) Y BOUNDING BOX
# ---------------------------------------------------------------------------
@st.cache_resource
def asegurar_indices_sqlite_metar(ruta_db):
    """Crea índices compuestos sobre metar_clean y activa WAL/NORMAL sin tocar la estructura del recopilador."""
    if not ruta_db or not os.path.isfile(ruta_db):
        return False
    try:
        with sqlite3.connect(ruta_db, timeout=15) as con:
            con.execute("PRAGMA journal_mode=WAL;")
            con.execute("PRAGMA synchronous=NORMAL;")
            con.execute("PRAGMA temp_store=MEMORY;")
            columnas = {
                fila[1] for fila in con.execute("PRAGMA table_info(metar_clean)")
            }
            if {"obs_time", "icao"}.issubset(columnas):
                con.execute(
                    "CREATE INDEX IF NOT EXISTS idx_metar_clean_obs_icao "
                    "ON metar_clean(obs_time, icao);"
                )
                con.execute(
                    "CREATE INDEX IF NOT EXISTS idx_metar_clean_icao_obs "
                    "ON metar_clean(icao, obs_time);"
                )
            if {"lat", "lon", "obs_time"}.issubset(columnas):
                con.execute(
                    "CREATE INDEX IF NOT EXISTS idx_metar_clean_bbox_obs "
                    "ON metar_clean(obs_time, lat, lon);"
                )
            con.commit()
        return True
    except sqlite3.Error:
        return False


def calcular_bounding_box_vista(lat_centro, lon_centro, zoom_mapa):
    """Calcula el bounding box geográfico visible (con margen de seguridad) a partir del centro y zoom."""
    z = max(2.0, min(20.0, float(zoom_mapa)))
    if z <= 2.35:
        return (-90.0, 90.0, -180.0, 180.0, True)
    span_lat = min(170.0, (195.0 / (2.0 ** (z - 1.5))) * 1.65)
    cos_lat = max(0.22, math.cos(math.radians(float(lat_centro))))
    span_lon = min(360.0, (290.0 / (2.0 ** (z - 1.5)) / cos_lat) * 1.65)
    if span_lon >= 340.0 or span_lat >= 165.0:
        return (-90.0, 90.0, -180.0, 180.0, True)
    lat_min = max(-90.0, float(lat_centro) - span_lat * 0.5)
    lat_max = min(90.0, float(lat_centro) + span_lat * 0.5)
    lon_min = float(lon_centro) - span_lon * 0.5
    lon_max = float(lon_centro) + span_lon * 0.5
    return (lat_min, lat_max, lon_min, lon_max, False)


def filtrar_oacis_por_bounding_box(dict_aeropuertos, bbox):
    """Devuelve la tupla ordenada de OACIs dentro del bounding box activo."""
    lat_min, lat_max, lon_min, lon_max, es_global = bbox
    if es_global:
        return tuple(sorted(dict_aeropuertos.keys()))
    cruza_antimeridiano = lon_min < -180.0 or lon_max > 180.0
    lon_min_norm = ((lon_min + 180.0) % 360.0) - 180.0
    lon_max_norm = ((lon_max + 180.0) % 360.0) - 180.0
    seleccionados = []
    for oaci, info in dict_aeropuertos.items():
        lat = info["lat"]
        if not (lat_min <= lat <= lat_max):
            continue
        lon = info["lon"]
        if cruza_antimeridiano:
            if lon >= lon_min_norm or lon <= lon_max_norm:
                seleccionados.append(oaci)
        else:
            if lon_min_norm <= lon <= lon_max_norm:
                seleccionados.append(oaci)
    seleccionados.sort()
    return tuple(seleccionados)


@st.cache_data(ttl=300, show_spinner=False)
def obtener_historico_metars(tuple_oacis, horas=36, bbox=None):
    """Lee exclusivamente metar_clean usando índices compuestos y filtro por bounding box; no realiza peticiones externas."""
    registros_por_estacion = {str(oaci).upper(): [] for oaci in tuple_oacis}
    if not registros_por_estacion:
        return registros_por_estacion, None

    ruta_db = RUTA_DB_METAR
    if not os.path.isfile(ruta_db):
        st.error(
            f"No se encuentra la base SQLite METAR: {ruta_db}. "
            "Ejecuta primero el recopilador para crear/actualizar metar_clean."
        )
        return registros_por_estacion, None

    asegurar_indices_sqlite_metar(ruta_db)

    limite = datetime.now(timezone.utc) - timedelta(hours=float(horas))
    max_dt_encontrado = None
    try:
        with sqlite3.connect(f"file:{os.path.abspath(ruta_db)}?mode=ro", uri=True, timeout=10) as con:
            con.execute("PRAGMA synchronous=NORMAL;")
            con.execute("PRAGMA temp_store=MEMORY;")
            con.execute("PRAGMA cache_size=-32768;")
            columnas = {
                fila[1] for fila in con.execute("PRAGMA table_info(metar_clean)")
            }
            requeridas = {"icao", "obs_time", "raw_metar"}
            if not requeridas.issubset(columnas):
                raise sqlite3.DatabaseError(
                    "La tabla metar_clean no contiene las columnas mínimas requeridas."
                )
            disponibles = [
                "icao", "obs_time", "raw_metar", "temp_c", "dewpoint_c",
                "humidity_pct", "qnh_hpa", "wind_dir_deg", "wind_speed_kt",
                "wind_gust_kt", "visibility_km", "phenomena_json", "clouds_json",
                "weather_code", "symbol_code", "simbolo", "delta_temp_24h",
            ]
            seleccion = [nombre for nombre in disponibles if nombre in columnas]
            limite_sql = limite.isoformat(timespec="seconds")

            clausula_bbox_sql = ""
            params_bbox = []
            if (
                bbox is not None
                and not bbox[4]
                and {"lat", "lon"}.issubset(columnas)
            ):
                lat_min, lat_max, lon_min, lon_max, _ = bbox
                if -180.0 <= lon_min and lon_max <= 180.0:
                    clausula_bbox_sql = " AND lat BETWEEN ? AND ? AND lon BETWEEN ? AND ?"
                    params_bbox = [lat_min, lat_max, lon_min, lon_max]

            oacis = [str(oaci).strip().upper() for oaci in registros_por_estacion]
            if len(oacis) <= 3500:
                sql_base = (
                    "SELECT " + ", ".join(seleccion)
                    + " FROM metar_clean WHERE obs_time >= ? AND icao IN ({})"
                    + clausula_bbox_sql
                )
                for inicio in range(0, len(oacis), 500):
                    bloque = oacis[inicio:inicio + 500]
                    marcadores = ",".join("?" for _ in bloque)
                    consulta = sql_base.format(marcadores)
                    for fila in con.execute(consulta, (limite_sql, *bloque, *params_bbox)):
                        r = dict(zip(seleccion, fila))
                        oaci = str(r.get("icao") or "").strip().upper()
                        if oaci not in registros_por_estacion:
                            continue
                        dt_metar = _datetime_utc(r.get("obs_time"))
                        if dt_metar is None or dt_metar < limite:
                            continue
                        metar = str(r.get("raw_metar") or "").strip()
                        if not metar:
                            continue
                        viento_dir = r.get("wind_dir_deg")
                        registro = {
                            "temp": r.get("temp_c"),
                            "punto_rocio": r.get("dewpoint_c"),
                            "humedad": r.get("humidity_pct"),
                            "pres": r.get("qnh_hpa"),
                            "vis": r.get("visibility_km"),
                            "viento_dir": viento_dir,
                            "viento_vel": r.get("wind_speed_kt"),
                            "viento_racha": r.get("wind_gust_kt"),
                            "dt": dt_metar,
                            "metar": metar,
                            "phenomena": _json_lista(r.get("phenomena_json")),
                            "clouds": _json_lista(r.get("clouds_json")),
                            "weather_code": r.get("weather_code"),
                            "symbol_code": r.get("symbol_code"),
                            "simbolo": r.get("simbolo"),
                            "codigo_fenomeno": r.get("symbol_code"),
                            "temp24h_delta_precalc": r.get("delta_temp_24h"),
                        }
                        registros_por_estacion[oaci].append(registro)
                        if max_dt_encontrado is None or dt_metar > max_dt_encontrado:
                            max_dt_encontrado = dt_metar
            else:
                consulta = (
                    "SELECT " + ", ".join(seleccion)
                    + " FROM metar_clean WHERE obs_time >= ?" + clausula_bbox_sql
                )
                for fila in con.execute(consulta, (limite_sql, *params_bbox)):
                    r = dict(zip(seleccion, fila))
                    oaci = str(r.get("icao") or "").strip().upper()
                    if oaci not in registros_por_estacion:
                        continue
                    dt_metar = _datetime_utc(r.get("obs_time"))
                    if dt_metar is None or dt_metar < limite:
                        continue
                    metar = str(r.get("raw_metar") or "").strip()
                    if not metar:
                        continue
                    viento_dir = r.get("wind_dir_deg")
                    registro = {
                        "temp": r.get("temp_c"),
                        "punto_rocio": r.get("dewpoint_c"),
                        "humedad": r.get("humidity_pct"),
                        "pres": r.get("qnh_hpa"),
                        "vis": r.get("visibility_km"),
                        "viento_dir": viento_dir,
                        "viento_vel": r.get("wind_speed_kt"),
                        "viento_racha": r.get("wind_gust_kt"),
                        "dt": dt_metar,
                        "metar": metar,
                        "phenomena": _json_lista(r.get("phenomena_json")),
                        "clouds": _json_lista(r.get("clouds_json")),
                        "weather_code": r.get("weather_code"),
                        "symbol_code": r.get("symbol_code"),
                        "simbolo": r.get("simbolo"),
                        "codigo_fenomeno": r.get("symbol_code"),
                        "temp24h_delta_precalc": r.get("delta_temp_24h"),
                    }
                    registros_por_estacion[oaci].append(registro)
                    if max_dt_encontrado is None or dt_metar > max_dt_encontrado:
                        max_dt_encontrado = dt_metar
    except (sqlite3.Error, OSError) as error:
        st.error(f"No se pudo leer metar_clean desde {ruta_db}: {error}")
        return registros_por_estacion, None

    for oaci, lista in registros_por_estacion.items():
        if lista:
            lista.sort(key=lambda registro: registro["dt"])
    return registros_por_estacion, max_dt_encontrado


# ---------------------------------------------------------------------------
# 5. PREPARACIÓN PRECALCULADA DE DATOS POR INSTANTE (CON NODOS PERSISTENTES)
# ---------------------------------------------------------------------------
COLUMNAS_DF_MAPA = [
    'oaci', 'aeropuerto', 'lat', 'lon', 'temperatura_num', 'temperatura_str',
    'color_temp', 'humedad_num', 'humedad_str', 'humedad_mapa_str', 'color_hum', 'cambio_num',
    'cambio_str', 'color_cambio', 'presion_num', 'presion_str', 'color_pres',
    'visibilidad_num', 'visibilidad_str', 'visibilidad_mapa_str', 'color_vis',
    'viento_dir_num', 'viento_vel_num', 'viento_racha_num', 'viento_direccion',
    'viento_flecha_grados', 'viento_flecha_visible', 'viento_velocidad',
    'viento_rachas', 'viento_texto_mapa', 'color_viento', 'simbolo',
    'color_simbolo', 'icon_data', 'fenomeno_icon_uri', 'metar', 'metar_24h', 'hora_metar', 'hora_mapa',
    'antiguedad_min', 'antiguedad_str', 'age_badge_style',
    'badge_temp_style', 'badge_hum_style', 'pres_style', 'vis_style',
    'cambio_style', 'viento_style', 'racha_style',
    'spark_titulo', 'spark_rango', 'spark_poly_pts', 'spark_area_pts', 'spark_symbol_marks',
    'spark_stroke', 'spark_fill', 'spark_ultimo_x', 'spark_ultimo_y',
     'spark_svg_display', 'spark_vacio_display', 'spark_vacio_texto', 'spark_eje_y', 'spark_eje_x',
    'spark_y_max', 'spark_y_mid', 'spark_y_min', 'spark_plot_x0', 'spark_y_label_x', 'spark_grid_x1', 'spark_grid_x2', 'spark_grid_x3', 'spark_grid_x4', 'spark_xaxis_padding', 'spark_cursor_x', 'spark_cursor_y',
    'spark_cursor_display', 'spark_hora_ref',
    'vis_temp', 'vis_cambio', 'vis_pres', 'vis_vis', 'vis_hum', 'vis_simbolo', 'vis_viento'
]


def procesar_datos_para_tiempo(
    dict_aeropuertos,
    registros_por_estacion,
    tiempo_seleccionado,
    indice_30m=None,
    variable_activa="Símbolos",
    incluir_tarjetas=True,
):
    if tiempo_seleccionado.tzinfo is None:
        tiempo_seleccionado = tiempo_seleccionado.replace(tzinfo=timezone.utc)
    else:
        tiempo_seleccionado = tiempo_seleccionado.astimezone(timezone.utc)

    cache_render = obtener_cache_renderizado_ram()
    cache_nodos = cache_render["nodos_estacion"]
    cache_estaciones = cache_render.setdefault("estaciones_estables", {})
    datos_mapa = []
    flechas_viento = []
    if indice_30m is not None:
        candidatos_oaci = (
            (oaci, indice_30m[oaci].get(tiempo_seleccionado, []))
            for oaci in indice_30m
            if oaci in dict_aeropuertos
        )
    else:
        candidatos_oaci = (
            (
                oaci,
                [
                    r for r in registros_por_estacion.get(oaci, [])
                    if redondear_a_30_minutos(r["dt"]) == tiempo_seleccionado
                ],
            )
            for oaci in dict_aeropuertos
        )

    for oaci, reps_cercanos in candidatos_oaci:
        if not reps_cercanos:
            continue
        info = dict_aeropuertos[oaci]

        # La identidad y posición de la estación no dependen del METAR.
        # Se conservan en una caché separada, reutilizable entre instantes.
        firma_estacion = (info.get("nombre"), info.get("lat"), info.get("lon"))
        estable_cacheado = cache_estaciones.get(oaci)
        if estable_cacheado is None or estable_cacheado[0] != firma_estacion:
            datos_estables = {
                "oaci": oaci,
                "aeropuerto": info["nombre"],
                "lat": info["lat"],
                "lon": info["lon"],
            }
            cache_estaciones[oaci] = (firma_estacion, datos_estables)
        else:
            datos_estables = estable_cacheado[1]

        rep_actual = min(
            reps_cercanos,
            key=lambda r: abs((r["dt"] - tiempo_seleccionado).total_seconds()),
        )
        dt_actual = rep_actual["dt"]
        metar_actual = rep_actual["metar"]
        # La tarjeta también depende del instante consultado: el cursor rojo del
        # gráfico debe moverse aunque el METAR más cercano siga siendo el mismo.
        clave_nodo = (
            oaci,
            dt_actual.isoformat(),
            metar_actual,
            tiempo_seleccionado.isoformat(),
            variable_activa,
            bool(incluir_tarjetas),
        )

        nodo = cache_nodos.get(clave_nodo)
        if nodo is None:
            temp_actual = rep_actual["temp"]
            humedad_actual = rep_actual.get("humedad")
            pres_actual = rep_actual["pres"]
            vis_actual = rep_actual["vis"]
            viento_dir = rep_actual.get("viento_dir")
            viento_vel = rep_actual.get("viento_vel")
            viento_racha = rep_actual.get("viento_racha")

            cambio_24h = rep_actual.get("temp24h_delta_precalc")
            metar_24h = ("Variación en 24 h" if cambio_24h is not None else "N/A") if incluir_tarjetas else ""

            nombre_archivo_icono = rep_actual.get("simbolo") or "unknown.svg"
            icon_data_obj = obtener_icon_data_cacheado(nombre_archivo_icono)
            hay_fenomeno_observado = bool(rep_actual.get("phenomena") or rep_actual.get("weather_code"))
            simbolo_actual = (rep_actual.get("codigo_fenomeno") or "—") if hay_fenomeno_observado else "—"

            vis_formateada = (
                str(int(round(float(vis_actual))))
                if vis_actual is not None and math.isclose(float(vis_actual), round(float(vis_actual)), rel_tol=0.0, abs_tol=1e-9)
                else f"{vis_actual:.1f}" if vis_actual is not None else "N/D"
            )
            vis_str = ("10+" if vis_actual >= 10.0 else vis_formateada) if vis_actual is not None else "N/D"
            vis_tabla_str = (
                (">10 km" if vis_actual >= 10.0 else f"{vis_formateada} km")
                if incluir_tarjetas and vis_actual is not None else ""
            )

            if incluir_tarjetas:
                hora_metar_str = dt_actual.strftime("%d/%m %H:%M UTC")
                hora_mapa_str = tiempo_seleccionado.strftime("%d/%m %H:%M UTC")
                antiguedad_min = max(0, int(round(abs((tiempo_seleccionado - dt_actual).total_seconds()) / 60.0)))
                antiguedad_str = f"{antiguedad_min}m" if antiguedad_min <= 15 else f"+{antiguedad_min}m"
                if antiguedad_min <= 15:
                    age_badge_style = "background:rgba(52,211,153,0.16);border:1px solid rgba(52,211,153,0.42);color:#6EE7B7;"
                elif antiguedad_min <= 45:
                    age_badge_style = "background:rgba(251,191,36,0.16);border:1px solid rgba(251,191,36,0.45);color:#FDE68A;"
                else:
                    age_badge_style = "background:rgba(248,113,113,0.18);border:1px solid rgba(248,113,113,0.50);color:#FCA5A5;"
                umbrales = evaluar_umbrales_estacion(
                    temp_actual, cambio_24h, pres_actual, vis_actual,
                    humedad_actual, viento_vel, viento_racha, hay_fenomeno_observado,
                )
                spark_datos = construir_datos_sparkline_24h(
                    registros_por_estacion.get(oaci, []),
                    tiempo_seleccionado,
                    variable_activa,
                )
            else:
                hora_metar_str = hora_mapa_str = antiguedad_str = ""
                antiguedad_min = None
                age_badge_style = ""
                umbrales = {}
                spark_datos = {}

            # La tarjeta conserva el porcentaje; la etiqueta dentro del círculo no lleva unidad.
            humedad_str = f"{humedad_actual:.0f}%" if humedad_actual is not None else ""
            humedad_mapa_str = f"{humedad_actual:.0f}" if humedad_actual is not None else ""
            es_vrb = isinstance(viento_dir, str) and viento_dir.strip().upper() == "VRB"
            es_calma = _es_numero_valido(viento_vel) and math.isclose(
                float(viento_vel), 0.0, abs_tol=1e-9
            )
            if incluir_tarjetas:
                viento_dir_str = (
                    f"{int(round(float(viento_dir))) % 360}°"
                    if viento_dir is not None and not es_vrb
                    else "VRB" if es_vrb else ""
                )
                if _es_numero_valido(viento_vel):
                    v_num = float(viento_vel)
                    v_fmt = str(int(round(v_num))) if math.isclose(v_num, round(v_num), abs_tol=1e-9) else f"{v_num:.1f}"
                    viento_vel_str = f"{v_fmt} kt"
                else:
                    viento_vel_str = "N/D"
                if _es_numero_valido(viento_racha):
                    r_num = float(viento_racha)
                    r_fmt = str(int(round(r_num))) if math.isclose(r_num, round(r_num), abs_tol=1e-9) else f"{r_num:.1f}"
                    viento_racha_str = f"{r_fmt} kt"
                else:
                    viento_racha_str = "—"
            else:
                viento_dir_str = viento_vel_str = viento_racha_str = ""

            if _es_numero_valido(viento_vel):
                viento_mapa_num = float(viento_vel)
                viento_mapa_fmt = (
                    str(int(round(viento_mapa_num)))
                    if math.isclose(viento_mapa_num, round(viento_mapa_num), rel_tol=0.0, abs_tol=1e-9)
                    else f"{viento_mapa_num:.1f}"
                )
            else:
                viento_mapa_fmt = ""
            texto_viento_mapa = (
                "CALMA" if _es_numero_valido(viento_vel) and math.isclose(float(viento_vel), 0.0, abs_tol=1e-9)
                else f"VRB {viento_mapa_fmt}" if es_vrb and viento_mapa_fmt
                else viento_mapa_fmt
            )
            color_viento = obtener_color_viento(viento_vel)
            if viento_vel == 0:
                color_viento_punto = [0, 0, 0, 0]
            else:
                color_viento_punto = color_viento

            trazos_viento = None
            if viento_vel is not None and not es_vrb:
                trazos_viento = crear_geometria_flecha_viento(
                    info["lat"], info["lon"], viento_dir, viento_vel, oaci=oaci
                )

            # Este objeto contiene exclusivamente valores meteorológicos y
            # presentación dependiente de la observación/instante.
            nodo = {
                "temperatura_num": temp_actual,
                "temperatura_str": (
                    f"{temp_actual:.0f}°"
                    if temp_actual is not None and pd.notna(temp_actual)
                    else ""
                ),
                "color_temp": obtener_color_temperatura(temp_actual),
                "humedad_num": humedad_actual,
                "humedad_str": humedad_str,
                "humedad_mapa_str": humedad_mapa_str,
                "color_hum": obtener_color_humedad(humedad_actual),
                "cambio_num": cambio_24h,
                "cambio_str": f"{cambio_24h:+.0f}°" if cambio_24h is not None else "",
                "color_cambio": obtener_color_cambio(cambio_24h),
                "presion_num": pres_actual,
                "presion_str": f"{pres_actual:.0f}" if pres_actual is not None else "",
                "color_pres": obtener_color_presion(pres_actual),
                "visibilidad_num": vis_actual,
                "visibilidad_str": vis_tabla_str,
                "visibilidad_mapa_str": vis_str,
                "color_vis": obtener_color_visibilidad(vis_actual),
                "viento_dir_num": viento_dir,
                "viento_vel_num": viento_vel,
                "viento_racha_num": viento_racha,
                "viento_direccion": viento_dir_str,
                "viento_flecha_grados": (
                    ((int(round(float(viento_dir))) + 180) % 360)
                    if viento_dir is not None and not es_vrb and not es_calma else 0
                ),
                "viento_flecha_visible": (
                    "↑" if viento_dir is not None and not es_vrb and not es_calma else ""
                ),
                "viento_velocidad": viento_vel_str,
                "viento_rachas": viento_racha_str,
                "viento_texto_mapa": texto_viento_mapa,
                "color_viento": color_viento_punto,
                "color_viento_flecha": color_viento,
                "simbolo": simbolo_actual,
                "fenomeno_icon_uri": icon_data_obj.get("url", "") if incluir_tarjetas else "",
                "color_simbolo": [70, 130, 180, 90],
                "icon_data": icon_data_obj,
                "metar": metar_actual,
                "metar_24h": metar_24h,
                "hora_metar": hora_metar_str,
                "hora_mapa": hora_mapa_str,
                "antiguedad_min": antiguedad_min,
                "antiguedad_str": antiguedad_str,
                "age_badge_style": age_badge_style,
                **({
                    "badge_temp_style": umbrales["badge_temp_style"],
                    "badge_hum_style": umbrales["badge_hum_style"],
                    "pres_style": umbrales["pres_style"],
                    "vis_style": umbrales["vis_style"],
                    "cambio_style": umbrales["cambio_style"],
                    "viento_style": umbrales["viento_style"],
                    "racha_style": umbrales["racha_style"],
                    **spark_datos,
                } if incluir_tarjetas else {}),
                "vis_temp": 1 if (temp_actual is not None and pd.notna(temp_actual)) else 0,
                "vis_cambio": 1 if (cambio_24h is not None and pd.notna(cambio_24h)) else 0,
                "vis_pres": 1 if (pres_actual is not None and pd.notna(pres_actual)) else 0,
                "vis_vis": 1 if (vis_actual is not None and pd.notna(vis_actual)) else 0,
                "vis_hum": 1 if (humedad_actual is not None and pd.notna(humedad_actual)) else 0,
                "vis_simbolo": 1 if simbolo_actual != "—" else 0,
                "vis_viento": 1 if (viento_vel is not None and pd.notna(viento_vel)) else 0,
                "_trazos_viento": trazos_viento,
            }
            cache_nodos[clave_nodo] = nodo

        # Se aplana únicamente al preparar la salida para Pandas/Deck.gl.
        # La caché temporal mantiene una sola copia lógica de los datos estables.
        nodo_salida = {**datos_estables, **nodo}

        if nodo_salida["_trazos_viento"] is not None:
            color_f = nodo_salida["color_viento_flecha"]
            for trazo in nodo_salida["_trazos_viento"]:
                flechas_viento.append({"path": trazo, "color": color_f})

        datos_mapa.append(nodo_salida)

    df_res = pd.DataFrame(datos_mapa, columns=COLUMNAS_DF_MAPA)
    df_flechas = pd.DataFrame(flechas_viento) if flechas_viento else pd.DataFrame(columns=["path", "color"])
    return {"df": df_res, "flechas": df_flechas}


def precargar_pasos_adyacentes(
    instantaneas,
    tiempos_disponibles,
    tiempo_objetivo,
    dict_aeropuertos,
    registros_por_estacion,
    idx_30m,
    variable_activa="Símbolos",
    incluir_tarjetas=True,
):
    """Pre-calcula en RAM los pasos horarios adyacentes (t ± 30 min y t ± 60 min)."""
    try:
        idx_actual = tiempos_disponibles.index(tiempo_objetivo)
    except ValueError:
        return
    for delta_pasos in (-1, 1, -2, 2):
        idx_vecino = idx_actual + delta_pasos
        if 0 <= idx_vecino < len(tiempos_disponibles):
            t_vecino = tiempos_disponibles[idx_vecino]
            clave_inst = (t_vecino, variable_activa, bool(incluir_tarjetas))
            if clave_inst not in instantaneas:
                instantaneas[clave_inst] = procesar_datos_para_tiempo(
                    dict_aeropuertos,
                    registros_por_estacion,
                    t_vecino,
                    idx_30m,
                    variable_activa=variable_activa,
                    incluir_tarjetas=incluir_tarjetas,
                )


# ---------------------------------------------------------------------------
# 6. ESTILOS CSS Y LEYENDA
# ---------------------------------------------------------------------------
st.markdown("""
<style>
  html, body, .stApp,
  [data-testid="stAppViewContainer"],
  [data-testid="stMain"],
  [data-testid="stMainBlockContainer"] {
      background: #13171E !important;
  }
  header[data-testid="stHeader"] {
      background: transparent !important;
      border: none !important;
      pointer-events: none !important;
  }
  header[data-testid="stHeader"] * {
      pointer-events: auto;
  }
  [data-testid="stToolbar"],
  [data-testid="stDecoration"],
  [data-testid="stStatusWidget"] {
      display: none !important;
  }
  [data-testid="stExpandSidebarButton"],
  [data-testid="stSidebarCollapsedControl"],
  [data-testid="collapsedControl"] {
      opacity: 0 !important;
      pointer-events: none !important;
      position: fixed !important;
      top: 12px !important;
      left: 12px !important;
      z-index: 1 !important;
  }
  [data-testid="stExpandSidebarButton"] button,
  [data-testid="stSidebarCollapsedControl"] button,
  [data-testid="collapsedControl"] button {
      pointer-events: auto !important;
      color: #F1F5F9 !important;
      background: transparent !important;
  }
  [data-testid="stSidebarCollapseButton"],
  [data-testid="stSidebarHeader"] [data-testid="stSidebarCollapseButton"],
  [data-testid="stSidebar"] [data-testid="stSidebarCollapseButton"],
  [data-testid="stSidebarHeader"] button,
  [data-testid="stSidebarCollapseButton"] button {
      opacity: 1 !important;
      visibility: visible !important;
      pointer-events: auto !important;
      transition: none !important;
  }
  [data-testid="stSidebarCollapseButton"] button,
  [data-testid="stSidebarHeader"] button {
      color: #F1F5F9 !important;
      background: rgba(37, 44, 56, 0.85) !important;
      border: 1px solid #384354 !important;
      border-radius: 7px !important;
  }
  [data-testid="stSidebarCollapseButton"] button:hover,
  [data-testid="stSidebarHeader"] button:hover {
      background: #2E3746 !important;
      border-color: #38BDF8 !important;
      color: #FFFFFF !important;
  }
  [data-testid="stSidebar"] {
      background: #171C24 !important;
      border-right: 1px solid #2A323F !important;
      position: relative !important;
      z-index: 10000 !important;
  }
  /* Los componentes HTML auxiliares (teclado, popup y animaciones) son
     iframes de 1 px. La regla global evita que alguno capture clics si
     Streamlit lo monta fuera de stMain tras seleccionar una región/país. */
  iframe[height="1"],
  iframe[height="1px"],
  [data-testid="stMain"] iframe[height="1"] {
      position: fixed !important;
      width: 1px !important;
      height: 1px !important;
      min-width: 1px !important;
      min-height: 1px !important;
      max-width: 1px !important;
      max-height: 1px !important;
      pointer-events: none !important;
      opacity: 0 !important;
  }

  @media (min-width: 769px) {
      section[data-testid="stSidebar"].metar-sidebar-expanded {
          min-width: 320px !important;
          max-width: 480px !important;
      }
  }
  section[data-testid="stSidebar"] > div,
  [data-testid="stSidebarContent"] {
      padding: 0.75rem 0.75rem 1.2rem 0.75rem !important;
  }
  [data-testid="stSidebar"] [data-testid="stVerticalBlock"] {
      gap: 0.65rem !important;
  }
  [data-testid="stSidebar"] label,
  [data-testid="stSidebar"] p,
  [data-testid="stSidebar"] span,
  [data-testid="stSidebar"] small {
      color: #DCE3EC !important;
  }
  [data-testid="stSidebar"] [data-testid="stVerticalBlockBorderWrapper"],
  [data-testid="stSidebar"] [data-testid="stVerticalBlockBorderWrapper"] > div,
  [data-testid="stSidebar"] [data-testid="stLayoutWrapper"] > [data-testid="stVerticalBlock"] {
      background: #1E242E !important;
      border-color: #2E3746 !important;
      border-radius: 10px !important;
  }
  [data-testid="stSidebar"] [data-testid="stVerticalBlockBorderWrapper"] {
      border: 1px solid #2E3746 !important;
      padding: 0.75rem 0.8rem 0.85rem 0.8rem !important;
  }
  [data-testid="stSidebar"] [data-testid="stVerticalBlockBorderWrapper"] > div {
      border: none !important;
      padding: 0 !important;
  }
  [data-testid="stSidebar"] [data-testid="stVerticalBlockBorderWrapper"] [data-testid="stVerticalBlock"] {
      gap: 0.5rem !important;
  }
  [data-testid="stSidebar"] [data-testid="stVerticalBlockBorderWrapper"] [data-testid="stMarkdownContainer"] p {
      margin-top: 0 !important;
      margin-bottom: 0 !important;
  }
  .sec-header {
      display: flex;
      align-items: center;
      justify-content: space-between;
      padding-bottom: 7px;
      margin-bottom: 2px;
      border-bottom: 1px solid #2B3442;
  }
  .sec-title-wrap {
      display: flex;
      align-items: center;
      gap: 7px;
  }
  .sec-bar {
      width: 4px;
      height: 15px;
      border-radius: 3px;
      display: inline-block;
      flex-shrink: 0;
  }
  .sec-title {
      font-size: 0.84rem;
      font-weight: 700;
      color: #F1F5F9 !important;
      letter-spacing: 0.01em;
  }
  .sec-badge {
      font-size: 0.7rem;
      font-weight: 600;
      padding: 2px 8px;
      border-radius: 999px;
      letter-spacing: 0.02em;
  }
  .pill-amber {
      background: rgba(255, 75, 75, 0.16);
      border: 1px solid rgba(255, 75, 75, 0.42);
      color: #FF8A8A !important;
      font-weight: 600;
      font-size: 0.73rem;
      padding: 2px 9px;
      border-radius: 999px;
      font-variant-numeric: tabular-nums;
  }
  .pill-sky {
      background: rgba(56, 189, 248, 0.16);
      border: 1px solid rgba(56, 189, 248, 0.38);
      color: #7DD3FC !important;
      font-weight: 600;
      font-size: 0.73rem;
      padding: 2px 9px;
      border-radius: 999px;
      font-variant-numeric: tabular-nums;
  }
  .pill-mint {
      background: rgba(52, 211, 153, 0.16);
      border: 1px solid rgba(52, 211, 153, 0.38);
      color: #6EE7B7 !important;
      font-weight: 600;
      font-size: 0.73rem;
      padding: 2px 9px;
      border-radius: 999px;
      font-variant-numeric: tabular-nums;
  }
  [data-testid="stSidebar"] [data-testid="stHorizontalBlock"] {
      gap: 0.38rem !important;
  }
  /* Reducir solo la separación vertical; conservar la separación horizontal original */
  [data-testid="stSidebar"] .st-key-grupo_botones_variables_metar [data-testid="stVerticalBlock"] {
      gap: 0 !important;
      row-gap: 0 !important;
  }
  [data-testid="stSidebar"] .st-key-grupo_botones_variables_metar [data-testid="stHorizontalBlock"] {
      gap: 0.38rem !important;
      column-gap: 0.38rem !important;
  }
  [data-testid="stSidebar"] .st-key-grupo_botones_variables_metar [data-testid="stElementContainer"] {
      margin-block: 0 !important;
      padding-block: 0 !important;
  }
  [data-testid="stSidebar"] .st-key-grupo_botones_variables_metar .stElementContainer,
  [data-testid="stSidebar"] .st-key-grupo_botones_variables_metar [data-testid="stMarkdownContainer"] {
      margin: 0 !important;
      padding: 0 !important;
  }
  /* Los marcadores HTML auxiliares se insertan como elementos Streamlit
     independientes. Ocultar solo su div interior deja una caja vacía que
     añade un hueco extra, especialmente entre «Símbolos» y la primera fila.
     Ocultamos el contenedor completo de esos marcadores. */
  [data-testid="stSidebar"] .st-key-grupo_botones_variables_metar [data-testid="stElementContainer"]:has(.metar-var-activa),
  [data-testid="stSidebar"] .st-key-grupo_botones_variables_metar [data-testid="stElementContainer"]:has(.metar-var-inactiva) {
      display: none !important;
  }
  [data-testid="stSidebar"] .stButton > button,
  [data-testid="stSidebar"] button[kind="secondary"],
  [data-testid="stSidebar"] button:disabled {
      background: #252C38 !important;
      color: #DCE3EC !important;
      border: 1px solid #384354 !important;
      border-radius: 7px !important;
      min-height: 2.05rem !important;
      height: 2.05rem !important;
      padding: 0 0.4rem !important;
      font-size: 0.79rem !important;
      font-weight: 500 !important;
      white-space: nowrap !important;
      opacity: 1 !important;
      box-shadow: none !important;
  }
  [data-testid="stSidebar"] .stButton > button:hover:not(:disabled),
  [data-testid="stSidebar"] button[kind="secondary"]:hover:not(:disabled) {
      background: #2E3746 !important;
      border-color: #54647D !important;
      color: #FFFFFF !important;
  }
  /* Hover uniforme para todos los botones del panel lateral,
     incluidos los botones de variable seleccionados (primary). */
  [data-testid="stSidebar"] .stButton > button:hover:not(:disabled),
  [data-testid="stSidebar"] button[kind="primary"]:hover:not(:disabled),
  [data-testid="stSidebar"] button[data-testid="baseButton-primary"]:hover:not(:disabled),
  [data-testid="stSidebar"] button[data-testid="stBaseButton-primary"]:hover:not(:disabled) {
      background: #3A4658 !important;
      border-color: #7DD3FC !important;
      color: #FFFFFF !important;
      box-shadow: 0 0 0 1px rgba(125, 211, 252, 0.28) !important;
      filter: brightness(1.08) !important;
  }
  html body [data-testid="stSidebar"] button[kind="primary"],
  html body [data-testid="stSidebar"] button[data-testid="baseButton-primary"],
  html body [data-testid="stSidebar"] button[data-testid="stBaseButton-primary"],
  html body [data-testid="stSidebar"] .metar-var-activa button {
      background: rgba(56, 189, 248, 0.20) !important;
      color: #F0F9FF !important;
      border: 1.5px solid #38BDF8 !important;
      border-radius: 7px !important;
      min-height: 2.05rem !important;
      height: 2.05rem !important;
      padding: 0 0.4rem !important;
      font-size: 0.79rem !important;
      font-weight: 600 !important;
      white-space: nowrap !important;
      box-shadow: 0 0 0 1px rgba(56, 189, 248, 0.22) !important;
  }

  .metar-time-range {
      -webkit-appearance: none !important;
      appearance: none !important;
      width: 100% !important;
      height: 5px !important;
      border-radius: 999px !important;
      background: #FF4B4B;
      outline: none !important;
      cursor: pointer !important;
      margin: 6px 0 4px 0 !important;
      display: block !important;
  }
  .metar-time-range::-webkit-slider-thumb {
      -webkit-appearance: none !important;
      appearance: none !important;
      width: 14px !important;
      height: 14px !important;
      border-radius: 50% !important;
      background: #FF4B4B !important;
      border: 2px solid #F8FAFC !important;
      box-shadow: 0 0 0 2px rgba(255, 75, 75, 0.35) !important;
      cursor: pointer !important;
      transition: transform 0.1s ease !important;
  }
  .metar-time-range::-webkit-slider-thumb:hover {
      transform: scale(1.15) !important;
  }
  .metar-time-range::-moz-range-thumb {
      width: 14px !important;
      height: 14px !important;
      border-radius: 50% !important;
      background: #FF4B4B !important;
      border: 2px solid #F8FAFC !important;
      box-shadow: 0 0 0 2px rgba(255, 75, 75, 0.35) !important;
      cursor: pointer !important;
  }
  [data-testid="stSidebar"] [data-testid="stElementContainer"]:has(iframe),
  [data-testid="stSidebar"] .element-container:has(iframe) {
      display: none !important;
      height: 0 !important;
      margin: 0 !important;
      padding: 0 !important;
  }
  html body [data-testid="stSidebar"] [data-testid="stSelectbox"] [data-baseweb="select"] > div {
      background-color: #252C38 !important;
      border: 1px solid #3D4A5E !important;
      box-shadow: none !important;
      border-radius: 7px !important;
      min-height: 36px !important;
      color: #F1F5F9 !important;
  }
  [data-testid="stSidebar"] [data-testid="stSelectbox"] [data-baseweb="select"] div,
  [data-testid="stSidebar"] [data-testid="stSelectbox"] [data-baseweb="select"] span {
      color: #F1F5F9 !important;
      background-color: transparent !important;
      font-size: 0.83rem !important;
      font-weight: 500 !important;
  }
  [data-testid="stSidebar"] [data-testid="stSelectbox"] [data-baseweb="select"] svg {
      fill: #94A3B8 !important;
      color: #94A3B8 !important;
  }
  [data-baseweb="popover"] [role="listbox"],
  [data-baseweb="popover"] [role="option"],
  [data-baseweb="popover"] ul,
  [data-baseweb="popover"] li {
      background-color: #1E242E !important;
      color: #F1F5F9 !important;
  }
  [data-baseweb="popover"] [role="option"]:hover,
  [data-baseweb="popover"] li:hover {
      background-color: #2E3746 !important;
      color: #6EE7B7 !important;
  }
  [data-stale="true"],
  .stDeckGlJsonChart,
  [data-testid="stDeckGlJsonChart"] {
      opacity: 1 !important;
      transition: none !important;
  }
  [data-testid="stMainBlockContainer"] {
      padding: 0 0.25rem !important;
      max-width: 100% !important;
  }
  [class*="st-key-mapa_paises_evento"],
  [class*="st-key-mapa_paises_evento"] > div,
  [class*="st-key-mapa_paises_evento"] iframe {
      height: 100vh !important;
      min-height: 100vh !important;
      max-height: 100vh !important;
  }
  /* La tarjeta conserva las coordenadas y el anclaje nativos de Deck.gl.
     Los contenedores del mapa permiten que sobresalga de sus límites. */
  [class*="st-key-mapa_paises_evento"],
  [class*="st-key-mapa_paises_evento"] > div,
  [class*="st-key-mapa_paises_evento"] [data-testid="stDeckGlJsonChart"],
  [data-testid="stDeckGlJsonChart"] {
      overflow: visible !important;
  }
  [data-testid="stDeckGlJsonChart"] .deck-tooltip,
  .deck-tooltip {
      /* La tarjeta puede sobresalir del mapa, pero nunca debe interceptar
         clics destinados a los controles de Streamlit situados debajo. */
      position: fixed !important;
      z-index: 2147483000 !important;
      margin: -24px 0 0 -6px !important;
      max-height: calc(100vh - 16px) !important;
      overflow-y: auto !important;
      box-sizing: border-box !important;
      pointer-events: none !important;
  }
</style>
""", unsafe_allow_html=True)


def mostrar_leyenda_variable(variable):
    notas_leyenda = {
        "Temperatura": "De tonos fríos a cálidos: temperaturas bajas a altas.",
        "Temp 24h": "Azul: descenso · blanco: sin cambio · rojo: ascenso.",
        "Presión": "Azul: presión baja · blanco: intermedia · rojo: alta.",
        "Visibilidad": "Rojo: visibilidad reducida · azul: buena visibilidad.",
        "Humedad": "Rojo: aire seco · amarillo: intermedio · azul: húmedo.",
        "Viento": "Velocidad en nudos (kt); VRB muestra color de intensidad sin flecha.",
    }
    nota_actual = notas_leyenda.get(variable, "")

    def mostrar_leyenda_gradiente(titulo, unidad, paradas):
        gradiente = ", ".join(f"{color} {posicion}%" for posicion, color, _ in paradas)
        etiquetas_html = "".join(
            f'<span style="color:#F8FAFC !important;">{etiqueta}</span>'
            for _, _, etiqueta in paradas
        )
        nota_html = (
            f'<div style="margin-top:6px;padding-top:5px;border-top:1px solid #262e3a;'
            f'font-size:0.71rem;color:#8e9bae;line-height:1.35;">'
            f'<span style="display:inline-block;width:10px;height:10px;border:2px solid #F5F5F5;'
            f'border-radius:50%;position:relative;vertical-align:middle;margin:0 5px 0 1px;">'
            f'<span style="position:absolute;width:3px;height:3px;background:#F5F5F5;'
            f'border-radius:50%;left:1.5px;top:1.5px;"></span></span>{nota_actual}</div>'
            if nota_actual else ""
        )
        html = f"""<div style="margin:4px 0 0 0;padding:8px 10px;
            background:#171C24;border:1px solid #2B3442;border-radius:8px;">
          <div style="display:flex;justify-content:space-between;align-items:center;
                      margin-bottom:6px;gap:8px;">
            <span style="font-weight:600;font-size:0.79rem;color:#E2E8F0 !important;">
              <span style="display:inline-block;width:6px;height:6px;border-radius:50%;background:#38BDF8;margin-right:6px;vertical-align:middle;"></span>{titulo}
            </span>
            <span style="font-size:0.71rem;color:#7DD3FC !important;font-weight:600;">{unidad}</span>
          </div>
          <div style="height:10px;border-radius:20px;
                      background:linear-gradient(90deg,{gradiente});"></div>
          <div style="display:flex;justify-content:space-between;gap:4px;
                      margin-top:5px;font-size:0.68rem;color:#F8FAFC !important;">
            {etiquetas_html}
          </div>
          {nota_html}
        </div>"""
        st.markdown(html, unsafe_allow_html=True)

    def mostrar_leyenda_viento():
        categorias = [
            ("#50B4EB", "1–4"), ("#00BEC8", "5–9"), ("#28BE64", "10–14"),
            ("#F5BE23", "15–19"), ("#F28C28", "20–24"), ("#DC2D2D", "≥25"),
        ]
        bloques = "".join(
            f'<div style="flex:1;text-align:center;min-width:0;">'
            f'<div style="height:9px;background:{color};border-radius:4px;"></div>'
            f'<div style="font-size:.66rem;margin-top:4px;color:#F8FAFC !important;">{rango}</div>'
            f'</div>'
            for color, rango in categorias
        )
        nota_html = (
            f'<div style="margin-top:6px;padding-top:5px;border-top:1px solid #262e3a;'
            f'font-size:0.71rem;color:#8e9bae;line-height:1.35;">'
            f'<span style="display:inline-block;width:10px;height:10px;border:2px solid #F5F5F5;'
            f'border-radius:50%;position:relative;vertical-align:middle;margin:0 5px 0 1px;">'
            f'<span style="position:absolute;width:3px;height:3px;background:#F5F5F5;'
            f'border-radius:50%;left:1.5px;top:1.5px;"></span></span>{nota_actual}</div>'
            if nota_actual else ""
        )
        html = f"""<div style="margin:4px 0 0 0;padding:8px 10px;
            background:#171C24;border:1px solid #2B3442;border-radius:8px;">
          <div style="display:flex;justify-content:space-between;align-items:center;
                      margin-bottom:6px;">
            <span style="font-weight:600;font-size:.79rem;color:#E2E8F0 !important;">
              <span style="display:inline-block;width:6px;height:6px;border-radius:50%;background:#38BDF8;margin-right:6px;vertical-align:middle;"></span>Velocidad del viento
            </span>
            <span style="font-size:.71rem;color:#7DD3FC !important;font-weight:600;">nudos (kt)</span>
          </div>
          <div style="display:flex;gap:4px;">{bloques}</div>
          {nota_html}
        </div>"""
        st.markdown(html, unsafe_allow_html=True)

    if variable == "Temperatura":
        mostrar_leyenda_gradiente("Temperatura", "°C", [
            (0, "#9370DB", "−20"), (14.3, "#6495ED", "−10"), (28.6, "#00BFFF", "0"),
            (42.9, "#32CD32", "10"), (57.1, "#FFD700", "20"), (78.6, "#FF7F50", "35"),
            (100, "#DC143C", "40+"),
        ])
    elif variable == "Temp 24h":
        mostrar_leyenda_gradiente("Cambio de temperatura", "°C en 24 h", [
            (0, "#0000FF", "−15"), (25, "#87CEFA", "−7,5"), (50, "#FFFFFF", "0"),
            (75, "#FFA500", "+7,5"), (100, "#FF0000", "+15"),
        ])
    elif variable == "Presión":
        mostrar_leyenda_gradiente("Presión atmosférica", "hPa", [
            (0, "#0000FF", "≤998"), (50, "#FFFFFF", "1013"), (100, "#FF0000", "≥1028"),
        ])
    elif variable == "Visibilidad":
        categorias_visibilidad = [
            ("#991B1B", "<1"), ("#EF4444", "1–2"), ("#F97316", "2–4"),
            ("#EAB308", "4–6"), ("#16A34A", "6–8"), ("#0EA5E9", "≥8"),
        ]
        bloques_visibilidad = "".join(
            f'<div style="flex:1;text-align:center;min-width:0;">'
            f'<div style="height:10px;background:{color};border-radius:4px;"></div>'
            f'<div style="font-size:.66rem;margin-top:4px;color:#F8FAFC !important;">{rango}</div>'
            f'</div>'
            for color, rango in categorias_visibilidad
        )
        nota_visibilidad = (
            f'<div style="margin-top:6px;padding-top:5px;border-top:1px solid #262e3a;'
            f'font-size:0.71rem;color:#8e9bae;line-height:1.35;">{nota_actual}</div>'
            if nota_actual else ""
        )
        st.markdown(f'''<div style="margin:4px 0 0 0;padding:8px 10px;
            background:#171C24;border:1px solid #2B3442;border-radius:8px;">
          <div style="display:flex;justify-content:space-between;align-items:center;margin-bottom:6px;">
            <span style="font-weight:600;font-size:.79rem;color:#E2E8F0 !important;">
              <span style="display:inline-block;width:6px;height:6px;border-radius:50%;background:#38BDF8;margin-right:6px;vertical-align:middle;"></span>Visibilidad
            </span>
            <span style="font-size:.71rem;color:#7DD3FC !important;font-weight:600;">km</span>
          </div>
          <div style="display:flex;gap:4px;">{bloques_visibilidad}</div>
          {nota_visibilidad}
        </div>''', unsafe_allow_html=True)
    elif variable == "Humedad":
        mostrar_leyenda_gradiente("Humedad relativa", "%", [
            (0, "#DC2323", "0"), (25, "#F57D23", "25"), (50, "#F5D22D", "50"),
            (70, "#46B95F", "70"), (85, "#2DAACD", "85"), (100, "#1437B4", "100"),
        ])
    elif variable == "Viento":
        mostrar_leyenda_viento()
    elif variable == "Símbolos":
        st.markdown(
            """<div style="margin:4px 0 0 0;padding:8px 10px;background:#171C24;
                border:1px solid #2B3442;border-radius:8px;font-size:0.73rem;
                color:#94A3B8;line-height:1.4;">
              <span style="display:inline-block;width:6px;height:6px;border-radius:50%;background:#38BDF8;margin-right:6px;vertical-align:middle;"></span>Iconos meteorológicos según las condiciones observadas en cada estación.
            </div>""",
            unsafe_allow_html=True,
        )


# ---------------------------------------------------------------------------
# 7. CARGA Y PREPARACIÓN DE DATOS
# ---------------------------------------------------------------------------
barra_carga_visor.progress(30, text="Leyendo catálogo de estaciones…")
df_mundo = cargar_aeropuertos_mundo()
barra_carga_visor.progress(45, text="Preparando estaciones y países…")

if df_mundo is not None and not df_mundo.empty:
    df_filtrado = df_mundo.copy()
    df_filtrado["ident"] = df_filtrado["ident"].astype(str).str.strip().str.upper()
    df_filtrado["country"] = df_filtrado["country"].astype(str).str.strip().str.upper()
    df_filtrado["latitude_deg"] = pd.to_numeric(df_filtrado["latitude_deg"], errors="coerce")
    df_filtrado["longitude_deg"] = pd.to_numeric(df_filtrado["longitude_deg"], errors="coerce")
    df_filtrado = df_filtrado[
        df_filtrado["ident"].str.fullmatch(r"[A-Z]{4}", na=False)
        & df_filtrado["latitude_deg"].between(-90, 90)
        & df_filtrado["longitude_deg"].between(-180, 180)
    ].drop_duplicates(subset=["ident"]).copy()
    # El visor de esta instalación trabaja exclusivamente con estaciones
    # situadas dentro de la región geográfica de Canarias.
    df_filtrado = df_filtrado[
        df_filtrado["latitude_deg"].between(CANARIAS_LAT_MIN, CANARIAS_LAT_MAX)
        & df_filtrado["longitude_deg"].between(CANARIAS_LON_MIN, CANARIAS_LON_MAX)
    ].copy()

    _centros_pais = (
        df_filtrado[df_filtrado["country"].str.fullmatch(r"[A-Z]{2}", na=False)]
        .groupby("country")[["latitude_deg", "longitude_deg"]]
        .median()
    )
    for _iso2, _centro in _centros_pais.iterrows():
        if _iso2 not in CATALOGO_MUNDIAL_ISO2:
            _etiqueta_extra = f"{_bandera_iso2(_iso2)} {_iso2}"
            if _etiqueta_extra not in PAISES_MAPA:
                PAISES_MAPA[_etiqueta_extra] = {
                    "lat": float(_centro["latitude_deg"]),
                    "lon": float(_centro["longitude_deg"]),
                    "zoom": 5.0,
                }

    capturar_tecla_temporal = inicializar_componente_teclado()

    dict_aeropuertos = {
        row["ident"]: {
            "nombre": row["name"],
            "lat": row["latitude_deg"],
            "lon": row["longitude_deg"],
            "pais": row["country"]
        }
        for _, row in df_filtrado.iterrows()
    }

    lat_ini = float(st.session_state.get("lat_centro", CANARIAS_CENTRO_LAT))
    lon_ini = float(st.session_state.get("lon_centro", CANARIAS_CENTRO_LON))
    zoom_ini = float(st.session_state.get("zoom_mapa", CANARIAS_ZOOM_INICIAL))
    bbox_activo = calcular_bounding_box_vista(lat_ini, lon_ini, zoom_ini)
    tuple_oacis = filtrar_oacis_por_bounding_box(dict_aeropuertos, bbox_activo)
    barra_carga_visor.progress(65, text="Consultando observaciones METAR…")
    registros_por_estacion, max_dt_encontrado = obtener_historico_metars(
        tuple_oacis, horas=36, bbox=bbox_activo
    )
    barra_carga_visor.progress(82, text="Construyendo la vista meteorológica…")

    if max_dt_encontrado:
        max_dt_eje = (
            max_dt_encontrado.astimezone(timezone.utc).replace(tzinfo=None)
            if max_dt_encontrado.tzinfo is not None
            else max_dt_encontrado
        )
        max_tiempo = redondear_a_30_minutos(
            max_dt_eje.replace(tzinfo=timezone.utc)
        ).replace(tzinfo=None)
        min_tiempo = max_tiempo - timedelta(hours=36)

        host_radar_timeline = None
        frames_radar_timeline = []
        try:
            host_radar_timeline, frames_radar_timeline = cargar_metadatos_radar_rainviewer()
        except Exception:
            pass

        horas_frames_radar = [
            datetime.fromtimestamp(int(frame["time"]), timezone.utc).replace(tzinfo=None)
            for frame in frames_radar_timeline
            if isinstance(frame, dict) and frame.get("time") is not None
        ]
        inicio_radar_timeline = min(horas_frames_radar) if horas_frames_radar else None
        ultimo_radar_real = max(horas_frames_radar) if horas_frames_radar else None
        if ultimo_radar_real:
            if ultimo_radar_real.minute < 15:
                fin_radar_eje = ultimo_radar_real.replace(minute=0, second=0, microsecond=0)
            elif ultimo_radar_real.minute < 45:
                fin_radar_eje = ultimo_radar_real.replace(minute=30, second=0, microsecond=0)
            else:
                fin_radar_eje = (ultimo_radar_real.replace(minute=0, second=0, microsecond=0)
                                 + timedelta(hours=1))
        else:
            fin_radar_eje = max_tiempo

        indice_30m_global = {}
        tiempos_con_metar = set()
        for _oaci, _reps in registros_por_estacion.items():
            if not _reps:
                continue
            _por_hora = {}
            for _r in _reps:
                _b = redondear_a_30_minutos(_r["dt"])
                _por_hora.setdefault(_b, []).append(_r)
                tiempos_con_metar.add(_b.replace(tzinfo=None))
            indice_30m_global[_oaci] = _por_hora

        ultimo_metar_con_datos = max(tiempos_con_metar) if tiempos_con_metar else max_tiempo
        max_tiempo = min(max_tiempo, ultimo_metar_con_datos)
        min_tiempo = max_tiempo - timedelta(hours=36)

        fin_eje_temporal = max_tiempo
        total_intervalos = int((fin_eje_temporal - min_tiempo).total_seconds() // 1800)
        tiempos_disponibles = [
            min_tiempo + timedelta(minutes=30 * i)
            for i in range(total_intervalos + 1)
        ]
        indice_ultimo_radar_eje = (
            max(0, min(len(tiempos_disponibles) - 1,
                       int(round((fin_radar_eje - min_tiempo).total_seconds() / 1800))))
            if ultimo_radar_real else len(tiempos_disponibles) - 1
        )

        clave_sesion_instantaneas = f"instantaneas_metar_v242_{bbox_activo[0]:.1f}_{bbox_activo[1]:.1f}_{bbox_activo[2]:.1f}_{bbox_activo[3]:.1f}"
        instantaneas = st.session_state.setdefault(clave_sesion_instantaneas, {})

        # -------------------------------------------------------------------
        # 8. FRAGMENTO INTERACTIVO
        # -------------------------------------------------------------------
        @st.fragment(run_every="700ms" if st.session_state.get("reproducir_bucle_radar", False) else None)
        def renderizar_visor_metar():
            opciones_variables = [
                "Símbolos", "Temperatura", "Temp 24h",
                "Presión", "Visibilidad", "Humedad", "Viento",
            ]

            if (
                "selected_time" not in st.session_state
                or st.session_state["selected_time"] not in tiempos_disponibles
            ):
                _idx_30m_init = indice_30m_global
                _tiempo_inicial = tiempos_disponibles[-1]
                for _t_cand in reversed(tiempos_disponibles):
                    _t_utc = (
                        _t_cand.replace(tzinfo=timezone.utc)
                        if _t_cand.tzinfo is None
                        else _t_cand.astimezone(timezone.utc)
                    )
                    _con_datos = sum(
                        1 for _oaci in dict_aeropuertos
                        if _idx_30m_init.get(_oaci, {}).get(_t_utc)
                    )
                    if _con_datos > 0:
                        _tiempo_inicial = _t_cand
                        break
                st.session_state["selected_time"] = _tiempo_inicial

            seleccionado_bucle = st.session_state["selected_time"]
            if seleccionado_bucle.tzinfo is None:
                seleccionado_bucle_utc = seleccionado_bucle.replace(tzinfo=timezone.utc)
            else:
                seleccionado_bucle_utc = seleccionado_bucle.astimezone(timezone.utc)
            frames_bucle_radar = sorted(
                [
                    f for f in frames_radar_timeline
                    if isinstance(f, dict) and f.get("time") is not None
                    and datetime.fromtimestamp(int(f["time"]), timezone.utc) <= seleccionado_bucle_utc
                ],
                key=lambda f: int(f["time"]),
            )[-4:]
            firma_bucle = (seleccionado_bucle.isoformat(), tuple(int(f["time"]) for f in frames_bucle_radar))
            if st.session_state.get("firma_bucle_radar") != firma_bucle:
                st.session_state["firma_bucle_radar"] = firma_bucle
                st.session_state["indice_frame_bucle_radar"] = max(0, len(frames_bucle_radar) - 1)
            st.session_state.setdefault("reproducir_bucle_radar", False)

            if (
                "variable_elegida" not in st.session_state
                or st.session_state["variable_elegida"] not in opciones_variables
            ):
                st.session_state["variable_elegida"] = "Símbolos"

            if "mostrar_etiquetas_mapa" not in st.session_state:
                st.session_state["mostrar_etiquetas_mapa"] = False

            indice_tiempo = tiempos_disponibles.index(st.session_state["selected_time"])
            hora_hud_str = st.session_state["selected_time"].strftime("%d/%m · %H:%M UTC")
            mins_hud = max(
                0, int((tiempos_disponibles[-1] - st.session_state["selected_time"]).total_seconds() // 60)
            )
            if mins_hud == 0:
                desfase_hud_str = "Último dato"
            else:
                hh_hud, mm_hud = divmod(mins_hud, 60)
                partes_hud = ([f"{hh_hud}h"] if hh_hud else []) + ([f"{mm_hud}m"] if mm_hud else [])
                desfase_hud_str = "−" + " ".join(partes_hud)

            if "ultima_secuencia_teclado_metar" not in st.session_state:
                st.session_state["ultima_secuencia_teclado_metar"] = 0

            paises_dict = PAISES_MAPA.copy()
            codigos_iso3_paises = CODIGOS_ISO3_PAISES_MAPA.copy()

            base_tiempo_ms = int(tiempos_disponibles[0].replace(tzinfo=timezone.utc).timestamp() * 1000)
            urls_precarga_radar = []
            if host_radar_timeline and frames_bucle_radar and st.session_state.get("mostrar_radar_mapa", False):
                z_pre = max(2, min(7, int(round(float(st.session_state.get("zoom_mapa", 4.0))))))
                n_pre = 2 ** z_pre
                lat_pre = max(-85.05112878, min(85.05112878, float(st.session_state.get("lat_centro", CANARIAS_CENTRO_LAT))))
                lon_pre = ((float(st.session_state.get("lon_centro", 7.0)) + 180.0) % 360.0) - 180.0
                xc = int((lon_pre + 180.0) / 360.0 * n_pre)
                yc = max(0, min(n_pre - 1, int((1.0 - math.asinh(math.tan(math.radians(lat_pre))) / math.pi) / 2.0 * n_pre)))
                for fb in frames_bucle_radar[-2:]:
                    base_fb = f"{host_radar_timeline}{fb['path'].rstrip('/')}"
                    for dx in range(-1, 2):
                        for dy in range(-1, 2):
                            if 0 <= yc + dy < n_pre:
                                urls_precarga_radar.append(f"{base_fb}/512/{z_pre}/{(xc + dx) % n_pre}/{yc + dy}/2/1_1.png")
            evento_teclado = capturar_tecla_temporal(
                variable_activa=st.session_state["variable_elegida"],
                hora_texto=hora_hud_str,
                desfase_texto=desfase_hud_str,
                es_ultimo=(mins_hud == 0),
                indice_tiempo=indice_tiempo,
                total_tiempos=len(tiempos_disponibles),
                indice_ultimo_radar=indice_ultimo_radar_eje,
                base_tiempo_ms=base_tiempo_ms,
                urls_precarga_radar=urls_precarga_radar,
                secuencia_procesada=st.session_state["ultima_secuencia_teclado_metar"],
                default=None,
                key="captura_teclas_tiempo_metar",
            )
            if isinstance(evento_teclado, dict):
                instante_tecla = evento_teclado.get("instante")
                secuencia_tecla = int(evento_teclado.get("secuencia", 0))
                id_evento = (instante_tecla, secuencia_tecla)
                if instante_tecla is not None and id_evento != st.session_state.get("ultimo_evento_teclado_metar"):
                    st.session_state["ultimo_evento_teclado_metar"] = id_evento
                    if secuencia_tecla > st.session_state["ultima_secuencia_teclado_metar"]:
                        st.session_state["ultima_secuencia_teclado_metar"] = secuencia_tecla
                    tecla = evento_teclado.get("tecla")
                    if tecla == "CambiarPaisHud":
                        pais_hud_sel = evento_teclado.get("pais_seleccionado")
                        if pais_hud_sel in paises_dict:
                            if pais_hud_sel != st.session_state.get("ultimo_pais_seleccionado"):
                                st.session_state["animacion_contorno_pais_ts"] = time.time_ns()
                            st.session_state["selector_pais_mapa"] = pais_hud_sel
                            st.session_state["lat_centro"] = paises_dict[pais_hud_sel]["lat"]
                            st.session_state["lon_centro"] = paises_dict[pais_hud_sel]["lon"]
                            st.session_state["zoom_mapa"] = paises_dict[pais_hud_sel]["zoom"]
                            st.session_state["ultimo_pais_seleccionado"] = pais_hud_sel
                            st.session_state["busqueda_iso3_activo"] = codigos_iso3_paises.get(pais_hud_sel)
                            st.session_state["animacion_estacion_ts"] = None
                            st.session_state["ultima_secuencia_teclado_metar"] = 0
                            st.rerun()
                    elif tecla == "CambiarEtiquetasHud":
                        st.session_state["mostrar_etiquetas_mapa"] = bool(evento_teclado.get("mostrar_etiquetas", False))
                    elif tecla in ("ArrowLeft", "ArrowRight"):
                        desplazamiento = -1 if tecla == "ArrowLeft" else 1
                        nuevo_indice = max(0, min(len(tiempos_disponibles) - 1, indice_tiempo + desplazamiento))
                        st.session_state["selected_time"] = tiempos_disponibles[nuevo_indice]
                    elif tecla == "5":
                        st.session_state["selected_time"] = tiempos_disponibles[indice_ultimo_radar_eje]
                    elif tecla == "SliderTiempo":
                        idx_slider = evento_teclado.get("indice_tiempo")
                        if idx_slider is not None:
                            nuevo_indice = max(0, min(len(tiempos_disponibles) - 1, int(idx_slider)))
                            st.session_state["selected_time"] = tiempos_disponibles[nuevo_indice]
                    elif tecla in opciones_variables:
                        st.session_state["variable_elegida"] = tecla
                    elif tecla in ("ArrowUp", "ArrowDown"):
                        var_destino = evento_teclado.get("variable_destino")
                        if var_destino in opciones_variables:
                            st.session_state["variable_elegida"] = var_destino
                        else:
                            indice_actual = opciones_variables.index(st.session_state["variable_elegida"])
                            desplazamiento = -1 if tecla == "ArrowUp" else 1
                            nuevo_indice = (indice_actual + desplazamiento) % len(opciones_variables)
                            st.session_state["variable_elegida"] = opciones_variables[nuevo_indice]

            # --- BUSCADOR INTELIGENTE: RESULTADOS AGRUPADOS ---
            # La limpieza se aplica antes de crear el widget para respetar
            # las reglas de estado de Streamlit (no modificarlo después).
            if st.session_state.pop("_limpiar_busqueda_mapa_pendiente", False):
                st.session_state["busqueda_general_mapa"] = ""
                st.session_state["_busqueda_mapa_opciones_ocultas"] = False

            with st.sidebar.container(border=True):
                st.markdown(
                    """<div class="sec-header">
                      <div class="sec-title-wrap">
                        <span class="sec-bar" style="background:#0EA5E9;"></span>
                        <span class="sec-title">Buscar en el mapa</span>
                      </div>
                      <span class="sec-badge pill-sky">Global</span>
                    </div>""",
                    unsafe_allow_html=True,
                )
                def reabrir_opciones_busqueda_mapa():
                    # Al modificar la consulta, volver a mostrar las sugerencias.
                    st.session_state["_busqueda_mapa_opciones_ocultas"] = False

                texto_busqueda_mapa = st.text_input(
                    "Buscar en el mapa",
                    key="busqueda_general_mapa",
                    placeholder="País, región, ciudad, aeropuerto u OACI…",
                    help="Las sugerencias se filtran en cada pulsación y desaparecen al elegir un destino.",
                    label_visibility="collapsed",
                    on_change=reabrir_opciones_busqueda_mapa,
                ).strip()

                def normalizar_busqueda_mapa(valor):
                    valor = unicodedata.normalize("NFKD", str(valor or ""))
                    valor = "".join(
                        caracter for caracter in valor
                        if not unicodedata.combining(caracter)
                    )
                    return re.sub(r"\s+", " ", valor.casefold()).strip()

                def similitud_busqueda_aproximada(consulta, candidato):
                    """Compara texto normalizado y también palabras sin importar el orden."""
                    consulta = normalizar_busqueda_mapa(consulta)
                    candidato = normalizar_busqueda_mapa(candidato)
                    if not consulta or not candidato:
                        return 0.0
                    directa = difflib.SequenceMatcher(None, consulta, candidato).ratio()
                    palabras_consulta = " ".join(sorted(consulta.split()))
                    palabras_candidato = " ".join(sorted(candidato.split()))
                    reordenada = difflib.SequenceMatcher(
                        None, palabras_consulta, palabras_candidato
                    ).ratio()
                    return max(directa, reordenada)

                consulta_mapa = normalizar_busqueda_mapa(texto_busqueda_mapa)
                resultados_areas = []
                resultados_estaciones = []

                # No recalcular coincidencias durante los reruns provocados
                # por la navegación temporal o el cambio de variable. La búsqueda
                # solo está activa mientras el campo contiene una consulta visible.
                busqueda_activa = bool(consulta_mapa) and not st.session_state.get(
                    "_busqueda_mapa_opciones_ocultas", False
                )
                if busqueda_activa:
                    # Regiones y países del catálogo geográfico existente.
                    for etiqueta_area in paises_dict:
                        if consulta_mapa in normalizar_busqueda_mapa(etiqueta_area):
                            tipo_area = (
                                "REGIÓN"
                                if etiqueta_area.startswith(("🌍", "🌐"))
                                else "PAÍS"
                            )
                            resultados_areas.append({
                                "etiqueta": f"{etiqueta_area} · {tipo_area}",
                                "tipo": "area",
                                "valor": etiqueta_area,
                                "categoria": tipo_area,
                                "aproximada": False,
                            })

                    # Si no hay coincidencia literal en áreas, probar similitud
                    # ortográfica (p. ej. «Islas Canorias» -> «Islas Canarias»).
                    if not resultados_areas and len(consulta_mapa) >= 4:
                        candidatas_areas = []
                        for etiqueta_area in paises_dict:
                            # Las etiquetas llevan una bandera/emblema al principio
                            # (p. ej. «🇩🇪 Alemania»). Para la similitud se compara
                            # solo el nombre, sin ese prefijo visual.
                            nombre_area_limpio = etiqueta_area.split(" ", 1)[-1]
                            puntuacion = similitud_busqueda_aproximada(
                                consulta_mapa, nombre_area_limpio
                            )
                            # Umbral menos restrictivo para admitir erratas cortas
                            # como «alemanio» -> «Alemania».
                            umbral_area = 0.82 if len(consulta_mapa) >= 8 else 0.80
                            if puntuacion >= umbral_area:
                                candidatas_areas.append((puntuacion, etiqueta_area))
                        candidatas_areas.sort(key=lambda item: item[0], reverse=True)
                        for puntuacion, etiqueta_area in candidatas_areas[:5]:
                            tipo_area = (
                                "REGIÓN"
                                if etiqueta_area.startswith(("🌍", "🌐"))
                                else "PAÍS"
                            )
                            resultados_areas.append({
                                "etiqueta": f"{etiqueta_area} · {tipo_area} · sugerencia",
                                "tipo": "area",
                                "valor": etiqueta_area,
                                "categoria": tipo_area,
                                "aproximada": True,
                                "puntuacion": puntuacion,
                            })

                    # Estaciones/aeropuertos: búsqueda simultánea por código,
                    # nombre y municipio, tolerante a mayúsculas y acentos.
                    # Reutilizar el catálogo durante las pulsaciones: no copiar ni
                    # normalizar miles de filas en cada rerun de Streamlit.
                    df_catalogo_busqueda = df_mundo if df_mundo is not None else pd.DataFrame()
                    if not df_catalogo_busqueda.empty:
                        columnas_necesarias = (
                            "ident", "name", "municipality", "country",
                            "latitude_deg", "longitude_deg",
                        )
                        for col_estacion in columnas_necesarias:
                            if col_estacion not in df_catalogo_busqueda.columns:
                                # No modificar el DataFrame original.
                                df_catalogo_busqueda = df_catalogo_busqueda.assign(
                                    **{col_estacion: ""}
                                )

                        clave_cache_busqueda = (
                            "catalogo_busqueda_normalizado",
                            id(df_catalogo_busqueda),
                            len(df_catalogo_busqueda),
                            tuple(df_catalogo_busqueda.columns),
                        )
                        cache_preparado = st.session_state.get("_cache_busqueda_estaciones")
                        if not cache_preparado or cache_preparado[0] != clave_cache_busqueda:
                            # Normalización vectorizada una sola vez por catálogo.
                            campos_normalizados = {}
                            for col in ("ident", "name", "municipality"):
                                serie = (
                                    df_catalogo_busqueda[col]
                                    .fillna("")
                                    .astype(str)
                                    .str.normalize("NFKD")
                                    .str.encode("ascii", "ignore")
                                    .str.decode("ascii")
                                    .str.casefold()
                                    .str.replace(r"\s+", " ", regex=True)
                                    .str.strip()
                                )
                                campos_normalizados[col] = serie
                            st.session_state["_cache_busqueda_estaciones"] = (
                                clave_cache_busqueda,
                                campos_normalizados,
                            )
                        else:
                            campos_normalizados = cache_preparado[1]

                        terminos_busqueda = [
                            normalizar_busqueda_mapa(t)
                            for t in texto_busqueda_mapa.split()
                            if normalizar_busqueda_mapa(t)
                        ]
                        mascara = pd.Series(True, index=df_catalogo_busqueda.index)
                        for termino in terminos_busqueda:
                            coincide = pd.Series(False, index=df_catalogo_busqueda.index)
                            for col in ("ident", "name", "municipality"):
                                coincide |= campos_normalizados[col].str.contains(
                                    re.escape(termino), regex=True, na=False
                                )
                            mascara &= coincide

                        indices_coincidencia = df_catalogo_busqueda.index[mascara]
                        if len(indices_coincidencia):
                            ids_norm = campos_normalizados["ident"].loc[indices_coincidencia]
                            nombres_norm = campos_normalizados["name"].loc[indices_coincidencia]
                            municipios_norm = campos_normalizados["municipality"].loc[indices_coincidencia]

                            # Ranking vectorizado, evitando DataFrame.apply por fila.
                            orden = pd.Series(5, index=indices_coincidencia, dtype="int8")
                            orden.loc[municipios_norm.str.startswith(consulta_mapa)] = 3
                            orden.loc[nombres_norm.str.startswith(consulta_mapa)] = 4
                            orden.loc[nombres_norm.eq(consulta_mapa)] = 2
                            orden.loc[municipios_norm.eq(consulta_mapa)] = 1
                            orden.loc[ids_norm.eq(consulta_mapa)] = 0

                            indices_ordenados = (
                                pd.DataFrame({
                                    "_orden": orden,
                                    "_nombre": df_catalogo_busqueda.loc[
                                        indices_coincidencia, "name"
                                    ].fillna("").astype(str),
                                })
                                .sort_values(["_orden", "_nombre"], kind="stable")
                                .head(12)
                                .index
                            )
                            for idx in indices_ordenados:
                                fila = df_catalogo_busqueda.loc[idx]
                                ident = str(fila.get("ident", "")).strip().upper()
                                nombre = str(fila.get("name", "")).strip()
                                ciudad = str(fila.get("municipality", "")).strip()
                                pais = str(fila.get("country", "")).strip().upper()
                                etiqueta = " · ".join(
                                    parte for parte in (ident, nombre, ciudad, pais) if parte
                                )
                                resultados_estaciones.append({
                                    "etiqueta": etiqueta or ident or nombre,
                                    "tipo": "estacion",
                                    "valor": ident,
                                    "aproximada": False,
                                })

                        # Segundo nivel aproximado para nombres/códigos de estación.
                        # Solo se ejecuta cuando la búsqueda literal no devuelve nada,
                        # y con consultas de al menos cuatro caracteres.
                        if not resultados_estaciones and len(consulta_mapa) >= 5:
                            # Tercer nivel: similitud ortográfica solo sobre un grupo
                            # reducido de candidatos plausibles. Evita comparar cada
                            # estación del catálogo con SequenceMatcher en cada tecla.
                            umbral_aprox = 0.80 if len(consulta_mapa) < 8 else 0.82
                            tokens_consulta = consulta_mapa.split()
                            primeras_letras = {t[0] for t in tokens_consulta if len(t) >= 3}
                            candidatos_reducidos = set()
                            for col in ("name", "municipality", "ident"):
                                serie = campos_normalizados[col].dropna()
                                mascara_candidatos = serie.map(
                                    lambda valor: bool(valor) and any(
                                        token and token[0] in primeras_letras
                                        for token in str(valor).split()
                                    )
                                )
                                candidatos_reducidos.update(
                                    serie[mascara_candidatos].unique().tolist()
                                )

                            mejores = []
                            with st.spinner("Buscando coincidencias aproximadas…"):
                                for candidato in candidatos_reducidos:
                                    puntuacion = similitud_busqueda_aproximada(
                                        consulta_mapa, candidato
                                    )
                                    if puntuacion >= umbral_aprox:
                                        mejores.append((puntuacion, candidato))

                            mejores.sort(key=lambda item: item[0], reverse=True)
                            indices_aprox = []
                            vistos_aprox = set()
                            for puntuacion, candidato in mejores[:20]:
                                for col in ("ident", "name", "municipality"):
                                    filas_candidatas = df_catalogo_busqueda.index[
                                        campos_normalizados[col].eq(candidato)
                                    ]
                                    for idx_aprox in filas_candidatas:
                                        ident_aprox = str(
                                            df_catalogo_busqueda.at[idx_aprox, "ident"]
                                        ).strip().upper()
                                        if ident_aprox and ident_aprox not in vistos_aprox:
                                            vistos_aprox.add(ident_aprox)
                                            indices_aprox.append((puntuacion, idx_aprox))
                                if len(indices_aprox) >= 12:
                                    break

                            for puntuacion, idx in sorted(
                                indices_aprox, key=lambda item: item[0], reverse=True
                            )[:8]:
                                fila = df_catalogo_busqueda.loc[idx]
                                ident = str(fila.get("ident", "")).strip().upper()
                                nombre = str(fila.get("name", "")).strip()
                                ciudad = str(fila.get("municipality", "")).strip()
                                pais = str(fila.get("country", "")).strip().upper()
                                etiqueta = " · ".join(
                                    parte for parte in (ident, nombre, ciudad, pais) if parte
                                )
                                resultados_estaciones.append({
                                    "etiqueta": (etiqueta or ident or nombre) + " · sugerencia",
                                    "tipo": "estacion",
                                    "valor": ident,
                                    "aproximada": True,
                                    "puntuacion": puntuacion,
                                })

                def ir_a_resultado_busqueda(resultado):
                    # Tras pulsar «Ir», limpiar la consulta en el siguiente ciclo
                    # (antes de recrear el widget) y dejar de ejecutar el fuzzy search.
                    st.session_state["_limpiar_busqueda_mapa_pendiente"] = True
                    st.session_state["_busqueda_mapa_opciones_ocultas"] = True
                    if resultado["tipo"] == "area":
                        area_elegida = resultado["valor"]
                        datos_area = paises_dict[area_elegida]
                        st.session_state["lat_centro"] = float(datos_area["lat"])
                        st.session_state["lon_centro"] = float(datos_area["lon"])
                        st.session_state["zoom_mapa"] = float(datos_area["zoom"])
                        st.session_state["ultimo_pais_seleccionado"] = area_elegida
                        st.session_state["animacion_estacion_ts"] = None
                        st.session_state["animacion_contorno_pais_ts"] = time.time_ns()
                        st.session_state["busqueda_iso3_activo"] = codigos_iso3_paises.get(
                            area_elegida
                        )
                        st.session_state["ultima_secuencia_teclado_metar"] = 0
                        st.rerun()
                    elif resultado["tipo"] == "estacion":
                        ident_elegido = resultado["valor"]
                        coincidencia_estacion = df_catalogo_busqueda[
                            df_catalogo_busqueda["ident"].astype(str).str.upper()
                            == str(ident_elegido).upper()
                        ]
                        if not coincidencia_estacion.empty:
                            fila_elegida = coincidencia_estacion.iloc[0]
                            lat_estacion = float(fila_elegida["latitude_deg"])
                            lon_estacion = float(fila_elegida["longitude_deg"])
                            st.session_state["lat_centro"] = lat_estacion
                            st.session_state["lon_centro"] = lon_estacion
                            st.session_state["zoom_mapa"] = 8.5
                            st.session_state["aeropuerto_seleccionado"] = ident_elegido
                            st.session_state["animacion_estacion_ts"] = time.time_ns()
                            st.session_state["animacion_estacion_lat"] = lat_estacion
                            st.session_state["animacion_estacion_lon"] = lon_estacion
                            st.session_state["animacion_contorno_pais_ts"] = None
                            st.session_state["busqueda_iso3_activo"] = None
                            st.session_state["ultima_secuencia_teclado_metar"] = 0
                            st.rerun()

                if consulta_mapa and not st.session_state.get("_busqueda_mapa_opciones_ocultas", False):
                    # Ordenar las áreas para que las coincidencias que empiezan
                    # por lo escrito aparezcan antes que las coincidencias parciales.
                    resultados_areas.sort(
                        key=lambda r: (
                            0 if not r.get("aproximada") else 1,
                            -r.get("puntuacion", 1.0),
                            0 if normalizar_busqueda_mapa(r["valor"]).lstrip("🌍🌐 ").startswith(consulta_mapa) else 1,
                            normalizar_busqueda_mapa(r["valor"]),
                        )
                    )

                    if resultados_areas:
                        st.markdown(
                            f'<div style="font-size:0.72rem;font-weight:800;'
                            f'letter-spacing:.05em;color:#94A3B8;margin:8px 0 5px;">'
                            f'🌍 REGIONES Y PAÍSES · {len(resultados_areas)}</div>',
                            unsafe_allow_html=True,
                        )
                        for indice, resultado in enumerate(resultados_areas[:8]):
                            col_nombre, col_ir = st.columns([5, 1], vertical_alignment="center")
                            # Fondo claro y texto oscuro explícitos: evita texto blanco
                            # heredado de los estilos globales del tema oscuro.
                            col_nombre.markdown(
                                f'<div style="background:#F8FAFC;color:#172033;'
                                f'border:1px solid #CBD5E1;border-radius:8px;'
                                f'padding:7px 9px;margin:2px 0;font-size:0.82rem;'
                                f'font-weight:600;line-height:1.25;">'
                                f'{resultado["etiqueta"]}</div>',
                                unsafe_allow_html=True,
                            )
                            if col_ir.button(
                                "Ir",
                                key=f"ir_area_busqueda_{indice}",
                                help=f"Localizar {resultado['valor']}",
                                use_container_width=True,
                            ):
                                ir_a_resultado_busqueda(resultado)

                    if resultados_estaciones:
                        st.markdown(
                            f'<div style="font-size:0.72rem;font-weight:800;'
                            f'letter-spacing:.05em;color:#94A3B8;margin:10px 0 5px;">'
                            f'✈️ ESTACIONES Y AEROPUERTOS · {len(resultados_estaciones)}</div>',
                            unsafe_allow_html=True,
                        )
                        for indice, resultado in enumerate(resultados_estaciones[:8]):
                            col_nombre, col_ir = st.columns([5, 1], vertical_alignment="center")
                            col_nombre.markdown(
                                f'<div style="background:#F8FAFC;color:#172033;'
                                f'border:1px solid #CBD5E1;border-radius:8px;'
                                f'padding:7px 9px;margin:2px 0;font-size:0.82rem;'
                                f'font-weight:600;line-height:1.25;">'
                                f'{resultado["etiqueta"]}</div>',
                                unsafe_allow_html=True,
                            )
                            if col_ir.button(
                                "Ir",
                                key=f"ir_estacion_busqueda_{indice}",
                                help=f"Localizar {resultado['etiqueta']}",
                                use_container_width=True,
                            ):
                                ir_a_resultado_busqueda(resultado)

                    if not resultados_areas and not resultados_estaciones:
                        st.markdown(
                            '<div style="color:#CBD5E1;font-size:.82rem;padding:8px 2px;">'
                            'No hay coincidencias. Prueba con otro nombre o código.</div>',
                            unsafe_allow_html=True,
                        )
                    elif len(resultados_areas) + len(resultados_estaciones) > 24:
                        st.caption("Mostrando las primeras coincidencias de cada categoría.")
                elif not consulta_mapa:
                    st.markdown(
                        '<div style="color:#94A3B8;font-size:.78rem;padding:5px 1px;">'
                        'Empieza a escribir: las sugerencias aparecerán aquí automáticamente.</div>',
                        unsafe_allow_html=True,
                    )

            iso3_activo = st.session_state.get("busqueda_iso3_activo")
            if "busqueda_iso3_activo" not in st.session_state:
                iso3_activo = codigos_iso3_paises.get(
                    st.session_state.get("selector_pais_mapa", "🌍 Sur de Europa")
                )

            # --- TARJETA 1: HORA DEL MAPA ---
            hora_inicio_barra = tiempos_disponibles[0]
            hora_fin_barra = tiempos_disponibles[-1]
            tiempo_seleccionado = st.session_state["selected_time"]
            minutos_retrocedidos = max(
                0, int((hora_fin_barra - tiempo_seleccionado).total_seconds() // 60)
            )
            if minutos_retrocedidos == 0:
                texto_retroceso = "Último dato"
            else:
                horas_retrocedidas, minutos_restantes = divmod(minutos_retrocedidos, 60)
                partes_retroceso = []
                if horas_retrocedidas:
                    partes_retroceso.append(f"{horas_retrocedidas}h")
                if minutos_restantes:
                    partes_retroceso.append(f"{minutos_restantes}m")
                texto_retroceso = "−" + " ".join(partes_retroceso)

            hora_visible = tiempo_seleccionado.strftime("%d/%m · %H:%M")

            with st.sidebar.container(border=True):
                st.markdown(
                    """<div class="sec-header">
                      <div class="sec-title-wrap">
                        <span class="sec-bar" style="background:#FF4B4B;"></span>
                        <span class="sec-title">Hora del mapa</span>
                      </div>
                      <span class="sec-badge pill-amber">UTC</span>
                    </div>""",
                    unsafe_allow_html=True,
                )

                def mover_tiempo(pasos):
                    idx_actual = tiempos_disponibles.index(st.session_state["selected_time"])
                    nuevo_idx = max(0, min(len(tiempos_disponibles) - 1, idx_actual + pasos))
                    nueva_hora = tiempos_disponibles[nuevo_idx]
                    st.session_state["selected_time"] = nueva_hora

                def ir_ultimo_tiempo():
                    st.session_state["selected_time"] = tiempos_disponibles[-1]

                col_menos, col_actual, col_mas = st.columns(3)
                with col_menos:
                    st.button("◀ 30m", key="btn_tiempo_menos", on_click=mover_tiempo, args=(-1,), width='stretch')
                with col_actual:
                    st.button("Último", key="btn_tiempo_ultimo", on_click=ir_ultimo_tiempo, width='stretch')
                with col_mas:
                    st.button("30m ▶", key="btn_tiempo_mas", on_click=mover_tiempo, args=(1,), width='stretch')

                clase_pill_retroceso = "pill-mint" if minutos_retrocedidos == 0 else "pill-amber"
                st.markdown(
                    f"""<div style="display:flex;justify-content:space-between;align-items:center;
                        background:#171C24;border:1px solid #2B3442;border-radius:8px;
                        padding:6px 10px;margin-top:2px;">
                      <span class="{clase_pill_retroceso}" style="display:inline-flex;align-items:center;justify-content:center;width:84px;min-width:84px;max-width:84px;box-sizing:border-box;white-space:nowrap;text-align:center;padding:1px 6px;font-size:11px;">{texto_retroceso}</span>
                      <span style="color:#F8FAFC !important;font-size:0.85rem;font-weight:700;
                          font-variant-numeric:tabular-nums;white-space:nowrap;">
                        {hora_visible} UTC
                      </span>
                    </div>""",
                    unsafe_allow_html=True,
                )

                pct_barra_sidebar = (indice_tiempo / max(1, len(tiempos_disponibles) - 1)) * 100.0
                total_eje = max(1, len(tiempos_disponibles) - 1)
                indice_metar_fin = tiempos_disponibles.index(max_tiempo)
                indice_radar_inicio = (
                    max(0, min(total_eje, int(round((inicio_radar_timeline - min_tiempo).total_seconds() / 1800))))
                    if inicio_radar_timeline else None
                )
                indice_radar_fin = (
                    max(0, min(total_eje, int(round((ultimo_radar_real - min_tiempo).total_seconds() / 1800))))
                    if ultimo_radar_real else None
                )
                pct_metar_fin = indice_metar_fin / total_eje * 100.0
                pct_radar_inicio = indice_radar_inicio / total_eje * 100.0 if indice_radar_inicio is not None else None
                pct_radar_fin = indice_radar_fin / total_eje * 100.0 if indice_radar_fin is not None else None
                etiqueta_inicio = hora_inicio_barra.strftime("%d/%m %H:%M")
                etiqueta_fin = hora_fin_barra.strftime("%d/%m %H:%M")
                st.markdown(
                    f"""<div id="metar-sidebar-slider-wrap" style="padding:2px 0 0 0;">
                      <div id="metar-sidebar-slider-host" data-pct="{pct_barra_sidebar:.2f}" style="width:100%;min-height:18px;display:flex;align-items:center;"></div>
                    </div>
                    <div style="margin-top:-2px;font-variant-numeric:tabular-nums;">
                      <div style="display:flex;justify-content:space-between;color:#94A3B8;
                                  font-size:0.68rem;margin-bottom:4px;">
                        <span>−36h</span><span>−24h</span><span>−12h</span><span>Ahora</span>
                      </div>
                      <div style="display:flex;justify-content:space-between;color:#CBD5E1;
                                  font-size:0.72rem;font-weight:500;border-top:1px solid #2B3442;padding-top:4px;">
                        <span>{etiqueta_inicio}</span><span>{etiqueta_fin}</span>
                      </div>
                      <div style="height:7px;border-radius:6px;overflow:hidden;background:#334155;margin-top:7px;position:relative;">
                        <div style="position:absolute;left:0;width:{pct_metar_fin:.2f}%;height:100%;background:#FF4B4B;"></div>
                        {f'<div style="position:absolute;left:{pct_radar_inicio:.2f}%;width:{max(0, pct_radar_fin-pct_radar_inicio):.2f}%;height:100%;background:#FACC15;mix-blend-mode:screen;"></div>' if pct_radar_inicio is not None else ''}
                        {f'<div style="position:absolute;left:{max(0, pct_radar_inicio):.2f}%;width:{max(0, min(pct_metar_fin, pct_radar_fin)-max(0, pct_radar_inicio)):.2f}%;height:100%;background:#D1D5DB;opacity:.9;"></div>' if pct_radar_inicio is not None and pct_radar_fin is not None and pct_radar_inicio < pct_metar_fin else ''}
                      </div>
                      <div style="display:flex;gap:10px;flex-wrap:wrap;margin-top:5px;font-size:.65rem;color:#AAB6C5;">
                        <span><span style="color:#FF4B4B;">●</span> METAR · 36 h</span>
                        <span><span style="color:#FACC15;">●</span> Radar</span>
                        <span><span style="color:#D1D5DB;">●</span> Coincidencia</span>
                      </div>
                    </div>""",
                    unsafe_allow_html=True,
                )

            # --- TARJETA 2: VARIABLE METEOROLÓGICA ---
            def seleccionar_variable(nombre_var):
                st.session_state["variable_elegida"] = nombre_var

            variable_elegida = st.session_state["variable_elegida"]

            with st.sidebar.container(border=True):
                st.markdown(
                    """<div class="sec-header">
                      <div class="sec-title-wrap">
                        <span class="sec-bar" style="background:#38BDF8;"></span>
                        <span class="sec-title">Variable meteorológica</span>
                      </div>
                    </div>""",
                    unsafe_allow_html=True,
                )
                st.toggle(
                    "Mostrar etiquetas (Texto)",
                    key="mostrar_etiquetas_mapa",
                    help="Activa o desactiva los textos de las estaciones en el mapa.",
                )
                st.session_state.setdefault("mostrar_tarjetas_mapa", False)
                st.toggle(
                    "Mostrar tarjetas emergentes",
                    key="mostrar_tarjetas_mapa",
                    help="Activa o desactiva las tarjetas al pasar el cursor por los símbolos. No afecta a los símbolos ni al tiempo seleccionado.",
                )
                mostrar_tarjetas_mapa = st.session_state["mostrar_tarjetas_mapa"]
                claves_variables = {
                    "Símbolos": "btn_var_simbolos",
                    "Temperatura": "btn_var_temperatura",
                    "Temp 24h": "btn_var_cambio24h",
                    "Presión": "btn_var_presion",
                    "Visibilidad": "btn_var_visibilidad",
                    "Humedad": "btn_var_humedad",
                    "Viento": "btn_var_viento",
                }
                def _render_boton_variable(nombre_var):
                    es_activa = nombre_var == variable_elegida
                    clase_wrap = "metar-var-activa" if es_activa else "metar-var-inactiva"
                    st.markdown(f'<div class="{clase_wrap}">', unsafe_allow_html=True)
                    st.button(
                        nombre_var,
                        key=claves_variables[nombre_var],
                        type="primary" if es_activa else "secondary",
                        on_click=seleccionar_variable,
                        args=(nombre_var,),
                        width='stretch',
                    )
                    st.markdown("</div>", unsafe_allow_html=True)

                with st.container(key="grupo_botones_variables_metar", gap=0):
                    _render_boton_variable("Símbolos")

                    pares_variables = [
                        ("Temperatura", "Temp 24h"),
                        ("Presión", "Visibilidad"),
                        ("Humedad", "Viento"),
                    ]
                    for var_izq, var_der in pares_variables:
                        c_izq, c_der = st.columns(2, gap="small")
                        with c_izq:
                            _render_boton_variable(var_izq)
                        with c_der:
                            _render_boton_variable(var_der)
                mostrar_leyenda_variable(variable_elegida)

            radar_disponible = False
            st.session_state.pop("url_mosaico_radar_activo", None)
            mensaje_estado_radar = ""
            try:
                host_radar, frames_radar = host_radar_timeline, frames_radar_timeline
                if not host_radar or not frames_radar:
                    raise ValueError("RainViewer no ha devuelto fotogramas disponibles.")
                ahora_utc = datetime.now(timezone.utc)
                seleccionado_utc = st.session_state["selected_time"]
                if seleccionado_utc.tzinfo is None:
                    seleccionado_utc = seleccionado_utc.replace(tzinfo=timezone.utc)
                else:
                    seleccionado_utc = seleccionado_utc.astimezone(timezone.utc)

                antiguedad_seleccion = (ahora_utc - seleccionado_utc).total_seconds()
                if 0 <= antiguedad_seleccion <= 2 * 60 * 60 + 10 * 60:
                    frame_mas_cercano = min(
                        frames_radar,
                        key=lambda frame: abs(
                            datetime.fromtimestamp(int(frame["time"]), timezone.utc).timestamp()
                            - seleccionado_utc.timestamp()
                        ),
                    )
                    diferencia_frame = abs(
                        datetime.fromtimestamp(int(frame_mas_cercano["time"]), timezone.utc)
                        .timestamp() - seleccionado_utc.timestamp()
                    )
                    if diferencia_frame <= 16 * 60:
                        ruta_frame = frame_mas_cercano["path"].rstrip("/")
                        url_base_frame_radar = f"{host_radar}{ruta_frame}"
                        st.session_state["url_mosaico_radar_activo"] = url_base_frame_radar
                        radar_disponible = True
                        mensaje_estado_radar = (
                            "Radar RainViewer · "
                            + datetime.fromtimestamp(
                                int(frame_mas_cercano["time"]), timezone.utc
                            ).strftime("%d/%m %H:%M UTC")
                            + " · actualización aprox. cada 10 min"
                        )
                    else:
                        mensaje_estado_radar = "Sin imagen de radar próxima a la hora seleccionada."
                else:
                    mensaje_estado_radar = "Radar disponible únicamente para las últimas 2 horas."
            except Exception:
                mensaje_estado_radar = "Radar no disponible temporalmente."

            if not st.session_state.get("radar_inicio_v2_aplicado", False):
                st.session_state["mostrar_radar_mapa"] = True
                st.session_state["radar_inicio_v2_aplicado"] = True
            else:
                st.session_state.setdefault("mostrar_radar_mapa", True)

            with st.sidebar.expander("Capas del mapa · Radar", expanded=False):
                st.toggle(
                    "Mostrar radar de precipitación",
                    key="mostrar_radar_mapa",
                    disabled=not radar_disponible,
                    help=(
                        "Activa el mosaico RainViewer."
                        if radar_disponible
                        else mensaje_estado_radar + " El control queda desactivado mientras no haya datos."
                    ),
                )
                if mensaje_estado_radar:
                    st.caption(mensaje_estado_radar)

                col_play, col_pause, col_stop = st.columns(3)
                bucle_en_marcha = st.session_state.get("reproducir_bucle_radar", False)
                with col_play:
                    if st.button(
                        "▶",
                        key="btn_bucle_radar_play",
                        help="Reproducir bucle radar",
                        type="primary" if bucle_en_marcha else "secondary",
                        disabled=(bucle_en_marcha or len(frames_bucle_radar) < 2
                                  or not st.session_state.get("mostrar_radar_mapa", False)),
                        width='stretch',
                    ):
                        st.session_state["reproducir_bucle_radar"] = True
                        st.rerun()
                with col_pause:
                    if st.button(
                        "Ⅱ",
                        key="btn_bucle_radar_pause",
                        help="Pausar bucle radar",
                        disabled=not bucle_en_marcha,
                        width='stretch',
                    ):
                        st.session_state["reproducir_bucle_radar"] = False
                        st.rerun()
                with col_stop:
                    if st.button("⏹", key="btn_bucle_radar_stop", help="Detener bucle radar", width='stretch'):
                        st.session_state["reproducir_bucle_radar"] = False
                        st.session_state["indice_frame_bucle_radar"] = max(0, len(frames_bucle_radar) - 1)
                        st.rerun()
                if frames_bucle_radar:
                    frame_bucle_actual = frames_bucle_radar[st.session_state.get("indice_frame_bucle_radar", len(frames_bucle_radar)-1)]
                    st.caption(
                        f"Bucle radar: {len(frames_bucle_radar)} fotogramas · "
                        + datetime.fromtimestamp(int(frame_bucle_actual["time"]), timezone.utc).strftime("%H:%M UTC")
                    )
                else:
                    st.caption("No hay fotogramas anteriores a esta hora para crear el bucle.")

                st.markdown(
                    """
                    <div style="box-sizing:border-box;width:100%;padding:9px 10px;
                                margin-top:8px;background:#202936;
                                border:1px solid #596579;border-radius:8px;
                                color:#FFFFFF;font-family:Arial,sans-serif;">
                      <div style="font-weight:700;font-size:12px;margin-bottom:8px;">
                        Escala de precipitación
                      </div>
                      <div style="height:13px;width:100%;border-radius:4px;
                                  background:linear-gradient(90deg,
                                  #3155C6 0%,#28A9E0 24%,#39C77A 48%,
                                  #F3D43B 70%,#F28B32 85%,#D93636 100%);">
                      </div>
                      <div style="display:flex;justify-content:space-between;
                                  font-size:10px;color:#E2E8F0;margin-top:6px;">
                        <span>Débil</span><span>Moderada</span>
                        <span>Fuerte</span><span>Muy fuerte</span>
                      </div>
                      <div style="font-size:10px;color:#AAB6C5;margin-top:5px;">
                        Referencia visual orientativa
                      </div>
                    </div>
                    """,
                    unsafe_allow_html=True,
                )

            map_style_elegido = "https://basemaps.cartocdn.com/gl/dark-matter-gl-style/style.json"
            tiempo_elegido = st.session_state["selected_time"]
            idx_30m_actual = indice_30m_global
            clave_inst_actual = (tiempo_elegido, variable_elegida, bool(mostrar_tarjetas_mapa))
            if clave_inst_actual not in instantaneas:
                instantaneas[clave_inst_actual] = procesar_datos_para_tiempo(
                    dict_aeropuertos,
                    registros_por_estacion,
                    tiempo_elegido,
                    idx_30m_actual,
                    variable_activa=variable_elegida,
                    incluir_tarjetas=mostrar_tarjetas_mapa,
                )

            precargar_pasos_adyacentes(
                instantaneas,
                tiempos_disponibles,
                tiempo_elegido,
                dict_aeropuertos,
                registros_por_estacion,
                idx_30m_actual,
                variable_activa=variable_elegida,
                incluir_tarjetas=mostrar_tarjetas_mapa,
            )

            paquete_instante = instantaneas[clave_inst_actual]
            df_aeropuertos = paquete_instante["df"]
            df_flechas_viento = paquete_instante["flechas"]
            estaciones_con_dato = len(df_aeropuertos)

            if variable_elegida == "Temperatura":
                col_color = "color_temp"
                col_texto = "temperatura_str"
                col_vis = "vis_temp"
            elif variable_elegida == "Temp 24h":
                col_color = "color_cambio"
                col_texto = "cambio_str"
                col_vis = "vis_cambio"
            elif variable_elegida == "Presión":
                col_color = "color_pres"
                col_texto = "presion_str"
                col_vis = "vis_pres"
            elif variable_elegida == "Visibilidad":
                col_color = "color_vis"
                col_texto = "visibilidad_mapa_str"
                col_vis = "vis_vis"
            elif variable_elegida == "Humedad":
                col_color = "color_hum"
                col_texto = "humedad_mapa_str"
                col_vis = "vis_hum"
            elif variable_elegida == "Símbolos":
                col_color = "color_simbolo"
                col_texto = "simbolo"
                col_vis = "vis_simbolo"
            else:
                col_color = "color_viento"
                col_texto = "viento_texto_mapa"
                col_vis = "vis_viento"

            df_mapa = df_aeropuertos
            df_calma = pd.DataFrame()
            if variable_elegida == "Viento" and not df_mapa.empty:
                mascara_calma = pd.to_numeric(df_mapa["viento_vel_num"], errors="coerce").eq(0)
                df_calma = df_mapa.loc[mascara_calma, ["lat", "lon"]]


            if "lat_centro" not in st.session_state:
                st.session_state["lat_centro"] = CANARIAS_CENTRO_LAT
                st.session_state["lon_centro"] = CANARIAS_CENTRO_LON
                st.session_state["zoom_mapa"] = CANARIAS_ZOOM_INICIAL

            ZOOM_MINIMO_MAPA = 2
            ZOOM_MAXIMO_MAPA = 20
            st.session_state["zoom_mapa"] = max(
                ZOOM_MINIMO_MAPA,
                min(ZOOM_MAXIMO_MAPA, float(st.session_state["zoom_mapa"])),
            )
            view_state = pdk.ViewState(
                latitude=st.session_state["lat_centro"],
                longitude=st.session_state["lon_centro"],
                zoom=st.session_state["zoom_mapa"],
                pitch=0,
            )

            es_simbolos = variable_elegida == "Símbolos"
            capa_circulo = pdk.Layer(
                "ScatterplotLayer",
                id="capa-metar-circulos",
                data=df_mapa,
                get_position="[lon, lat]",
                get_fill_color=col_color,
                get_radius=f"{col_vis} * {500 if es_simbolos else (7500 if variable_elegida == 'Viento' else 14500)}",
                radius_min_pixels=0 if es_simbolos else 0,
                radius_max_pixels=1 if es_simbolos else 18,
                update_triggers={
                    "get_fill_color": [col_color, tiempo_elegido.isoformat()],
                    "get_radius": [col_vis, variable_elegida],
                },
                auto_highlight=not es_simbolos,
                highlight_color=[56, 189, 248, 235],
                pickable=not es_simbolos,
            )

            lista_capas = []

            url_radar_activa = (
                st.session_state.get("url_mosaico_radar_activo")
                if st.session_state.get("mostrar_radar_mapa", False)
                else None
            )
            if (url_radar_activa and frames_bucle_radar
                    and st.session_state.get("reproducir_bucle_radar", False)):
                idx_frame = st.session_state.get(
                    "indice_frame_bucle_radar", len(frames_bucle_radar) - 1
                )
                frame_bucle = frames_bucle_radar[max(
                    0, min(len(frames_bucle_radar) - 1, idx_frame)
                )]
                url_radar_activa = f"{host_radar_timeline}{frame_bucle['path'].rstrip('/')}"
                st.session_state["indice_frame_bucle_radar"] = (
                    idx_frame + 1
                ) % len(frames_bucle_radar)
            if st.session_state.get("mostrar_radar_mapa", False):
                lista_capas.extend(
                    crear_capas_radar_rainviewer(
                        url_radar_activa if radar_disponible else None,
                        st.session_state["lat_centro"],
                        st.session_state["lon_centro"],
                        st.session_state["zoom_mapa"],
                    )
                )

            lista_capas.append(capa_circulo)
            if variable_elegida == "Viento" and not df_calma.empty:
                lista_capas.append(pdk.Layer(
                    "ScatterplotLayer",
                    id="capa-viento-calma-aro",
                    data=df_calma,
                    get_position="[lon, lat]",
                    get_radius=7500,
                    radius_min_pixels=4,
                    radius_max_pixels=18,
                    stroked=True,
                    filled=False,
                    get_line_color=[245, 245, 245, 255],
                    get_line_width=2,
                    line_width_min_pixels=1.5,
                    pickable=False,
                ))
                lista_capas.append(pdk.Layer(
                    "ScatterplotLayer",
                    id="capa-viento-calma-centro",
                    data=df_calma,
                    get_position="[lon, lat]",
                    get_fill_color=[245, 245, 245, 255],
                    get_radius=1100,
                    radius_min_pixels=1.5,
                    radius_max_pixels=3,
                    pickable=False,
                ))

            capa_texto = pdk.Layer(
                "TextLayer",
                id="capa-metar-etiquetas",
                data=df_mapa,
                visible=bool(st.session_state["mostrar_etiquetas_mapa"]),
                get_position="[lon, lat]",
                get_text=col_texto,
                get_size=f"{col_vis} * 13",
                get_color=[0, 0, 0, 255],
                get_alignment_baseline="'center'",
                get_text_anchor="'middle'",
                get_pixel_offset=[0, 0],
                update_triggers={
                    "get_text": [col_texto, tiempo_elegido.isoformat()],
                    "get_size": [col_vis, variable_elegida],
                },
                pickable=True,
            )
            lista_capas.append(capa_texto)

            capa_iconos = pdk.Layer(
                "IconLayer",
                id="capa-metar-iconos",
                data=df_mapa,
                visible=bool(es_simbolos),
                get_position="[lon, lat]",
                get_icon="icon_data",
                get_size="vis_simbolo * 45000",
                sizeUnits="meters",
                size_scale=1,
                sizeMinPixels=0,
                sizeMaxPixels=40,
                update_triggers={
                    "get_icon": [tiempo_elegido.isoformat()],
                    "get_size": [tiempo_elegido.isoformat()],
                },
                auto_highlight=True,
                highlight_color=[56, 189, 248, 235],
                pickable=bool(es_simbolos and mostrar_tarjetas_mapa),
            )
            lista_capas.append(capa_iconos)

            if variable_elegida == "Viento" and not df_flechas_viento.empty:
                capa_flechas_viento = pdk.Layer(
                    "PathLayer",
                    id="capa-metar-viento",
                    data=df_flechas_viento,
                    get_path="path",
                    get_color="color",
                    get_width=3,
                    width_units="pixels",
                    width_min_pixels=2,
                    width_max_pixels=3,
                    pickable=False,
                )
                lista_capas.append(capa_flechas_viento)

            deck = pdk.Deck(
                layers=lista_capas,
                initial_view_state=view_state,
                views=[pdk.View(
                    type="MapView",
                    controller={"minZoom": ZOOM_MINIMO_MAPA, "maxZoom": ZOOM_MAXIMO_MAPA},
                )],
                map_style=map_style_elegido,
                tooltip=({
                    "html": """
                        <div style="min-width:255px;max-width:308px;font-family:Arial,sans-serif;overflow:hidden;border-radius:9px;">
                          <div style="background:rgba(23,28,36,0.88);border-bottom:1px solid #2B3442;padding:7px 10px;">
                            <div style="display:flex;justify-content:space-between;align-items:center;gap:8px;font-size:10px;margin-bottom:3px;white-space:nowrap;">
                              <span style="color:#FF7B7B;font-weight:700;">● {oaci}</span>
                              <span style="display:inline-flex;align-items:center;gap:6px;color:#94A3B8;">
                                <span>{hora_mapa}</span>
                              </span>
                            </div>
                            <div style="font-size:13px;font-weight:700;color:#F8FAFC;line-height:1.25;">
                              {aeropuerto}
                            </div>
                          </div>
                          <div style="padding:8px 10px;background:rgba(30,36,46,0.88);">
                            <div style="display:grid;grid-template-columns:1fr 1fr;gap:5px 12px;align-items:center;">
                              <div>
                                <div style="font-size:9px;color:#94A3B8;margin-bottom:2px;">FENÓMENO</div>
                                <img src="{fenomeno_icon_uri}" alt="Fenómeno meteorológico" style="width:29px;height:29px;object-fit:contain;vertical-align:middle;filter:drop-shadow(0 1px 2px rgba(0,0,0,.35));" />
                              </div>
                              <div>
                                <div style="font-size:9px;color:#94A3B8;margin-bottom:2px;">TEMPERATURA (ºC) · T24h</div>
                                <div style="display:flex;align-items:baseline;gap:7px;white-space:nowrap;">
                                  <span style="{badge_temp_style}font-weight:700;font-size:14px;padding:1px 8px;border-radius:999px;display:inline-block;">{temperatura_str}</span>
                                  <b style="{cambio_style};font-size:11px;">{cambio_str}</b>
                                </div>
                              </div>
                              <div>
                                <div style="font-size:9px;color:#94A3B8;margin-bottom:2px;">HUMEDAD</div>
                                <span style="{badge_hum_style}font-weight:700;font-size:14px;padding:1px 9px;border-radius:999px;display:inline-block;">{humedad_str}</span>
                              </div>
                              <div>
                                <div style="font-size:9px;color:#94A3B8;margin-bottom:2px;">VIENTO · RACHAS</div>
                                <b style="{viento_style};white-space:nowrap;">
                                  <span style="display:inline-block;font-size:16px;line-height:12px;transform:rotate({viento_flecha_grados}deg);margin-right:3px;color:#38BDF8;">{viento_flecha_visible}</span>{viento_velocidad}
                                </b>
                                <span style="font-size:10px;color:#AAB6C5;margin-left:5px;">({viento_rachas})</span>
                              </div>
                              <div><div style="font-size:9px;color:#94A3B8;">PRESIÓN</div><b style="{pres_style}">{presion_str} hPa</b></div>
                              <div><div style="font-size:9px;color:#94A3B8;">VISIBILIDAD</div><b style="{vis_style}">{visibilidad_str}</b></div>
                            </div>
                            <div style="border-top:1px solid #2B3442;margin-top:7px;padding-top:6px;">
                              <div style="display:flex;justify-content:space-between;align-items:center;font-size:9px;color:#94A3B8;margin-bottom:3px;">
                                <span style="font-weight:700;color:#CBD5E1;">{spark_titulo}</span>
                                <span style="font-variant-numeric:tabular-nums;">{spark_rango}</span>
                              </div>
                              <div style="display:{spark_svg_display};background:#151A22;border:1px solid #303B4B;border-radius:6px;padding:5px 5px 4px;box-sizing:border-box;">
                                <div style="position:relative;display:flex;align-items:stretch;width:100%;height:64px;">
                                  <svg width="100%" height="64" viewBox="0 0 278 64" preserveAspectRatio="none" style="display:block;flex:1;min-width:0;overflow:visible;">
                                    <line x1="{spark_plot_x0}" y1="4" x2="277" y2="4" stroke="#64748B" stroke-width=".8" opacity=".65" stroke-dasharray="3 3"/>
                                    <text x="{spark_y_label_x}" y="7" fill="#CBD5E1" font-size="8" text-anchor="end">{spark_y_max}</text>
                                    <text x="{spark_y_label_x}" y="33" fill="#CBD5E1" font-size="8" text-anchor="end">{spark_y_mid}</text>
                                    <text x="{spark_y_label_x}" y="59" fill="#CBD5E1" font-size="8" text-anchor="end">{spark_y_min}</text>
                                    <line x1="{spark_plot_x0}" y1="30" x2="277" y2="30" stroke="#64748B" stroke-width=".8" opacity=".55" stroke-dasharray="3 3"/>
                                    <line x1="{spark_plot_x0}" y1="56" x2="277" y2="56" stroke="#64748B" stroke-width=".8" opacity=".65" stroke-dasharray="3 3"/>
                                    <line x1="{spark_plot_x0}" y1="4" x2="{spark_plot_x0}" y2="56" stroke="#475569" stroke-width=".7" opacity=".55"/>
                                    <line x1="{spark_grid_x1}" y1="4" x2="{spark_grid_x1}" y2="56" stroke="#475569" stroke-width=".6" opacity=".4" stroke-dasharray="2 3"/>
                                    <line x1="{spark_grid_x2}" y1="4" x2="{spark_grid_x2}" y2="56" stroke="#475569" stroke-width=".6" opacity=".4" stroke-dasharray="2 3"/>
                                    <line x1="{spark_grid_x3}" y1="4" x2="{spark_grid_x3}" y2="56" stroke="#475569" stroke-width=".6" opacity=".4" stroke-dasharray="2 3"/>
                                    <line x1="{spark_grid_x4}" y1="4" x2="{spark_grid_x4}" y2="56" stroke="#475569" stroke-width=".6" opacity=".4" stroke-dasharray="2 3"/>
                                    <line x1="{spark_grid_x4}" y1="4" x2="{spark_grid_x4}" y2="56" stroke="#475569" stroke-width=".7" opacity=".55"/>
                                    <polygon points="{spark_area_pts}" fill="{spark_fill}"/>
                                    <polyline fill="none" stroke="{spark_stroke}" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round" points="{spark_poly_pts}"/>
                                    <circle cx="{spark_ultimo_x}" cy="{spark_ultimo_y}" r="3.2" fill="{spark_stroke}" stroke="#151A22" stroke-width="1.2"/>
                                    <line x1="{spark_cursor_x}" y1="3" x2="{spark_cursor_x}" y2="57" stroke="#F43F5E" stroke-width="1.8" opacity=".95" style="display:{spark_cursor_display};"/>
                                    <circle cx="{spark_cursor_x}" cy="{spark_cursor_y}" r="4" fill="#F43F5E" stroke="#FFE4E6" stroke-width="1.2" style="display:{spark_cursor_display};"/>
                                  </svg>
                                </div>
                                <div style="display:flex;justify-content:space-between;gap:2px;padding:3px 2px 0 {spark_xaxis_padding};color:#94A3B8;font-size:9px;line-height:11px;white-space:nowrap;">
                                  <span>−36 h</span><span>−27 h</span><span>−18 h</span><span>−9 h</span><span>Ahora</span>
                                </div>
                              </div>
                              <div style="display:{spark_vacio_display};font-size:10px;color:#64748B;padding:2px 0;">{spark_vacio_texto}</div>
                            </div>
                            <div style="border-top:1px solid #2B3442;margin-top:7px;padding-top:6px;">
                              <div style="font-size:9px;font-weight:700;color:#A78BFA;margin-bottom:2px;">MENSAJE METAR ORIGINAL</div>
                              <div style="font-size:10px;line-height:1.3;color:#CBD5E1;white-space:normal;overflow-wrap:anywhere;">{metar}</div>
                            </div>
                          </div>
                        </div>
                    """,
                    "style": {
                        "backgroundColor": "rgba(30,36,46,0.88)",
                        "color": "#FFFFFF",
                        "padding": "0px",
                        "borderRadius": "9px",
                        "border": "1px solid #2E3746",
                        "boxShadow": "0 4px 16px rgba(0,0,0,0.45)",
                        "maxWidth": "312px",
                        "zIndex": "1000",
                    },
                } if mostrar_tarjetas_mapa else None),
            )

            hay_datos_para_mapa = bool(not df_aeropuertos.empty or radar_disponible)

            texto_estaciones = (
                f"{estaciones_con_dato:,} ESTACIONES PARA ESTA HORA"
                if estaciones_con_dato
                else "0 ESTACIONES PARA ESTA HORA"
            )
            estado_radar = "DISPONIBLE" if radar_disponible else "NO DISPONIBLE"
            color_radar = "#34D399" if radar_disponible else "#FBBF24"
            hora_estado = tiempo_elegido.strftime("%d/%m/%Y · %H:%M UTC")
            detalle_radar = (
                "RainViewer conserva únicamente las últimas 2 horas de imágenes."
                if "últimas 2 horas" in mensaje_estado_radar.lower()
                else mensaje_estado_radar
            )
            cabecera_principal.markdown(
                f"""<div style="display:flex;align-items:center;justify-content:space-between;gap:12px;
                    flex-wrap:wrap;margin:2px 0 10px;padding:11px 15px;
                    background:#171C24;border:1px solid #303A49;border-radius:10px;
                    color:#E2E8F0;font-family:Arial,sans-serif;">
                  <div style="min-width:180px;">
                    <div style="font-size:15px;font-weight:700;letter-spacing:.04em;">METAR GLOBAL</div>
                    <div style="font-size:10px;color:#94A3B8;margin-top:3px;">VISOR METEOROLÓGICO AERONÁUTICO · v2.50</div>
                  </div>
                  <div style="display:flex;gap:22px;align-items:center;flex-wrap:wrap;">
                    <div title="Estaciones con METAR válido en el intervalo seleccionado">
                      <div style="font-size:12px;font-weight:700;color:{'#34D399' if estaciones_con_dato else '#FBBF24'};">{texto_estaciones}</div>
                    </div>
                    <div title="{detalle_radar}">
                      <div style="font-size:9px;color:#94A3B8;">RADAR PARA ESTA HORA</div>
                      <div style="font-size:11px;font-weight:700;color:{color_radar};">● {estado_radar}</div></div>
                    <div><div style="font-size:9px;color:#94A3B8;">INTERVALO SELECCIONADO</div>
                      <div style="font-size:11px;font-weight:600;">{hora_estado}</div></div>
                  </div>
                </div>""",
                unsafe_allow_html=True,
            )
            inicio_principal.pydeck_chart(
                deck,
                width='stretch',
                height=1000,
                # Clave estable: evita destruir y volver a montar el canvas WebGL
                # en cada cambio de hora/variable (pantalla negra durante la carga).
                key="mapa_paises_evento",
            )
            # La cabecera ya contiene los valores reales y el mapa está montado:
            # se retira únicamente el panel de espera, sin tocar la cabecera.
            panel_espera_principal.empty()

            slot_animacion_visor = st.empty()
            nonce_estacion = st.session_state.get("animacion_estacion_ts")
            nonce_estacion_renderizada = st.session_state.get("animacion_estacion_renderizada")
            nonce_animacion = st.session_state.get("animacion_contorno_pais_ts")
            nonce_renderizado = st.session_state.get("animacion_contorno_pais_renderizada")

            if nonce_estacion and nonce_estacion != nonce_estacion_renderizada:
                try:
                    html_estacion = crear_html_animacion_estacion(
                        st.session_state.get("animacion_estacion_lat", st.session_state["lat_centro"]),
                        st.session_state.get("animacion_estacion_lon", st.session_state["lon_centro"]),
                        nonce_estacion,
                    )
                    with slot_animacion_visor:
                        components.html(html_estacion, height=1, width=1, scrolling=False)
                    st.session_state["animacion_estacion_renderizada"] = nonce_estacion
                except Exception:
                    st.session_state["animacion_estacion_renderizada"] = nonce_estacion
            elif hay_datos_para_mapa and iso3_activo and nonce_animacion and nonce_animacion != nonce_renderizado:
                try:
                    geojson_animacion = cargar_contorno_pais(iso3_activo)
                    if geojson_animacion:
                        html_animacion = crear_html_animacion_contorno(
                            geojson_animacion,
                            st.session_state["lat_centro"],
                            st.session_state["lon_centro"],
                            st.session_state["zoom_mapa"],
                            nonce_animacion,
                        )
                        with slot_animacion_visor:
                            components.html(html_animacion, height=1, width=1, scrolling=False)
                    st.session_state["animacion_contorno_pais_renderizada"] = nonce_animacion
                except Exception:
                    st.session_state["animacion_contorno_pais_renderizada"] = nonce_animacion
            else:
                slot_animacion_visor.empty()



        barra_carga_visor.progress(95, text="Montando el mapa…")
        renderizar_visor_metar()
        panel_espera_principal.empty()
    else:
        inicio_principal.warning(
            "No se encontraron reportes METAR válidos en `metar_clean` (SQLite) para las estaciones visibles."
        )
        panel_espera_principal.empty()
else:
    inicio_principal.error("No se pudo cargar o crear la base de datos de aeropuertos.")
    panel_espera_principal.empty()

