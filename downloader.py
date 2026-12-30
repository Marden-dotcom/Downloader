# -*- coding: utf-8 -*-
# ============================================================================
#  Универсальный загрузчик видео, аудио и файлов v2.0
#  + Конвертер и медиа-редактор (сжатие под МБ, водяной знак, склейка)
#  + Локальный ИИ-пересказ + Чат с видео + Менеджер локальных моделей (Gemma 3/4, Qwen, DeepSeek)
#  + Встроенный плеер с визуализатором, скриншотами, раскадровкой 4x4 и A-B повтором
#  + Умный парсер страниц, фильтры плейлистов, планировщик, автовыключение ПК
#  + Сетевой модуль (Прокси HTTP/SOCKS5 + локальный туннель по ссылке)
#  + Праздничные темы и физика частиц (снег, дождь, листья с коллизиями)
# ============================================================================

import base64
import gzip
import html
import json
import math
import os
import random
import re
import shutil
import struct
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
import urllib.request
import zipfile
from datetime import datetime, timedelta
from urllib.parse import urlsplit, quote, unquote, parse_qs

import importlib

class _LazyYtDlp:
    def __init__(self):
        self._mod = None
    def _load(self):
        if self._mod is None:
            self._mod = importlib.import_module("yt_dlp")
        return self._mod
    def __getattr__(self, name):
        return getattr(self._load(), name)

yt_dlp = _LazyYtDlp()

def sanitize_filename(s, restricted=False, is_id=False):
    s = re.sub(r'[<>:"/\\|?*\x00-\x1f]+', "_", str(s or "")).strip(" .")
    return s[:200] or "file"

from PySide6.QtCore import (Qt, QThread, Signal, QSettings, QUrl, QTimer,
                            QEvent, QSize, QStandardPaths, QBuffer, QByteArray,
                            QIODevice, QRect)
from PySide6.QtGui import (QAction, QIcon, QPixmap, QPainter, QPen, QColor,
                           QDesktopServices, QCloseEvent, QPalette, QFont,
                           QShortcut, QKeySequence, QMouseEvent,
                           QPainterPath, QImage, QCursor)
from PySide6.QtNetwork import QNetworkProxy, QLocalServer, QLocalSocket
from PySide6.QtWidgets import (
    QApplication, QMainWindow, QWidget, QLabel, QLineEdit, QPushButton,
    QVBoxLayout, QHBoxLayout, QGroupBox, QComboBox, QProgressBar, QTextEdit,
    QCheckBox, QDialog, QRadioButton, QMessageBox, QSystemTrayIcon,
    QListWidget, QListWidgetItem, QDialogButtonBox, QMenu, QFileDialog,
    QColorDialog, QTabWidget, QSlider, QStackedWidget, QTimeEdit
)

try:
    from PySide6.QtMultimedia import (QMediaPlayer, QAudioOutput,
                                      QMediaDevices, QAudioBufferOutput)
    HAS_AUDIO_BUFFER = True
except ImportError:
    from PySide6.QtMultimedia import QMediaPlayer, QAudioOutput, QMediaDevices
    QAudioBufferOutput = None
    HAS_AUDIO_BUFFER = False

from PySide6.QtMultimediaWidgets import QVideoWidget

QWebEngineView = None
QWebEngineProfile = None
QWebEnginePage = None
try:
    import importlib.util
    HAS_WEBENGINE = importlib.util.find_spec("PySide6.QtWebEngineWidgets") is not None
except Exception:
    HAS_WEBENGINE = False

def _ensure_webengine():
    global QWebEngineView, QWebEngineProfile, QWebEnginePage
    if QWebEngineView is None and HAS_WEBENGINE:
        from PySide6.QtWebEngineWidgets import QWebEngineView as _V
        from PySide6.QtWebEngineCore import QWebEngineProfile as _P, QWebEnginePage as _Pg
        QWebEngineView, QWebEngineProfile, QWebEnginePage = _V, _P, _Pg

IS_FROZEN = getattr(sys, "frozen", False)

# ----------------------------------------------------------------------------
# Конфигурация
# ----------------------------------------------------------------------------

APP_NAME = "Универсальный загрузчик"
APP_VERSION = "2.0"
ORG_NAME = "UniversalDownloader"

LAYOUT_RU = "йцукенгшщзхъфывапролджэячсмитьбю."
LAYOUT_EN = "qwertyuiopasdfghjkl;'zxcvbnm,./"

VIDEO_HOSTS = (
    "youtube.com", "youtu.be",
    "vk.com", "vkvideo.ru", "vk.ru", "vkvideo",
    "rutube.ru", "tiktok.com", "vimeo.com",
    "dzen.ru", "ok.ru", "twitch.tv", "dailymotion.com",
    "soundcloud.com",
)

VIDEO_EXTENSIONS = (
    ".mp4", ".mkv", ".avi", ".mov", ".webm", ".m4v",
    ".flv", ".ts", ".wmv", ".mpg", ".mpeg", ".3gp",
)

AUDIO_EXTENSIONS = (".mp3", ".m4a", ".aac", ".opus", ".ogg", ".wav", ".flac")

IMAGE_EXTENSIONS = (
    ".jpg", ".jpeg", ".png", ".gif", ".webp", ".bmp", ".tiff", ".tif",
    ".svg", ".heic", ".avif", ".jfif", ".ico",
)

DIRECT_FILE_EXTENSIONS = VIDEO_EXTENSIONS + AUDIO_EXTENSIONS + IMAGE_EXTENSIONS
SEARCH_IMAGE_EXTS = (".jpg", ".jpeg", ".png", ".webp")

LOCAL_MEDIA_FILTER = ("Видео и аудио (*.mp4 *.mkv *.avi *.mov *.webm *.m4v "
                      "*.flv *.ts *.wmv *.mpg *.mpeg *.3gp *.mp3 *.m4a "
                      "*.aac *.opus *.ogg *.wav *.flac);;"
                      "Видео (*.mp4 *.mkv *.avi *.mov *.webm);;"
                      "Аудио (*.mp3 *.m4a *.aac *.opus *.ogg *.wav *.flac);;"
                      "Все файлы (*)")

CONVERT_MEDIA_FILTER = (
    "Медиафайлы (*.jpg *.jpeg *.png *.gif *.webp *.bmp *.tiff *.tif *.ico "
    "*.heic *.avif *.jfif *.mp4 *.mkv *.avi *.mov *.webm *.m4v *.flv *.ts "
    "*.wmv *.mpg *.mpeg *.3gp *.mp3 *.m4a *.aac *.opus *.ogg *.wav *.flac);;"
    "Изображения (*.jpg *.jpeg *.png *.gif *.webp *.bmp *.tiff *.tif "
    "*.ico *.heic *.avif *.jfif);;"
    "Видео (*.mp4 *.mkv *.avi *.mov *.webm *.m4v *.flv *.ts *.wmv *.mpg "
    "*.mpeg *.3gp);;"
    "Аудио (*.mp3 *.m4a *.aac *.opus *.ogg *.wav *.flac);;"
    "Все файлы (*)")

CONVERT_FORMATS = [
    ("jpg", "Изображение — JPG (сжатый, совместимый)"),
    ("png", "Изображение — PNG (без потерь)"),
    ("webp", "Изображение — WebP"),
    ("bmp", "Изображение — BMP"),
    ("ico", "Изображение — ICO (иконка 256×256)"),
    ("mp3_320", "Аудио — MP3 320 kbps (максимальное качество)"),
    ("mp3_192", "Аудио — MP3 192 kbps (стандарт)"),
    ("m4a", "Аудио — M4A / AAC"),
    ("wav", "Аудио — WAV (без сжатия)"),
    ("flac", "Аудио — FLAC (без потерь)"),
    ("ogg", "Аудио — OGG"),
    ("mp4", "Видео — MP4 (H.264 + AAC, универсальный)"),
    ("mkv", "Видео — MKV"),
    ("webm", "Видео — WebM"),
    ("gif", "Видео — GIF (анимация, 15 fps, до 480px)"),
    ("mp4_small", "Видео — MP4 (Сжать для мессенджеров, 720p)"),
    ("mp4_vertical", "Видео — MP4 9:16 для Shorts / Reels / TikTok "
                     "(размытый фон)"),
]

CONVERT_EXT = {
    "jpg": ".jpg", "png": ".png", "webp": ".webp", "bmp": ".bmp",
    "ico": ".ico",
    "mp3_320": ".mp3", "mp3_192": ".mp3", "m4a": ".m4a",
    "wav": ".wav", "flac": ".flac", "ogg": ".ogg",
    "mp4": ".mp4", "mkv": ".mkv", "webm": ".webm", "gif": ".gif",
    "mp4_small": ".mp4", "mp4_vertical": ".mp4",
}

IMAGE_GIF_FORMATS = ("jpg", "png", "webp", "bmp", "ico", "gif")
IMAGE_TARGETS = ("jpg", "png", "webp", "bmp", "ico")
AUDIO_TARGETS = ("mp3_320", "mp3_192", "m4a", "wav", "flac", "ogg")
VIDEO_TARGETS = ("mp4", "mkv", "webm", "gif", "mp4_small", "mp4_vertical")

CATEGORY_NAMES = {"video": "Видео", "photo": "Фото", "audio": "Музыка"}
GENERIC_TITLES = {
    "", "video", "audio", "image", "photo", "media", "download", "index",
    "watch", "file", "unknown", "untitled", "без названия", "видео",
    "фото", "музыка", "аудио", "картинка", "изображение", "clip", "track",
    "story", "reel", "shorts", "post", "status", "embed", "player",
}

CONFLICT_MODES = {
    "ask": "Вариант А — Спрашивать (с галочкой «Применить ко всем»)",
    "keep_all": "Вариант Б — Всегда сохранять оба файла (№2, №3...)",
    "smart_queue": "Вариант В — Автонумерация в очереди, спрашивать только для старых",
}

FILENAME_TEMPLATES = [
    ("default", "Стандартное — Название.ext", "%(title)s.%(ext)s"),
    ("author_title", "Автор - Название.ext", "%(uploader,channel|Автор)s - %(title)s.%(ext)s"),
    ("date_title", "Дата - Название.ext", "%(upload_date>%Y-%m-%d|Без_даты)s - %(title)s.%(ext)s"),
    ("author_date_title", "[Автор] Дата - Название.ext", "[%(uploader,channel|Автор)s] %(upload_date>%Y-%m-%d|Без_даты)s - %(title)s.%(ext)s"),
]

SORT_SUBMODES = {
    "category": "По типу (Видео / Фото / Музыка)",
    "author": "По типу и автору (Видео / Имя_Автора)",
    "date": "По типу и дате (Видео / ГГГГ-ММ)",
}

SUPPORTED_BROWSERS = ("нет", "firefox", "chrome", "chromium", "edge",
                      "opera", "brave", "vivaldi", "whale", "файл cookies.txt")

NO_COOKIE_VALUES = ("нет", "файл cookies.txt", "")

MP3_BITRATES = (320, 192)
MAX_VIDEO_PRESETS = 8
MAX_AUDIO_PRESETS = 5
MAX_LOG_LINES = 300
MAX_SEARCH_RESULTS = 40

WIKIMEDIA_API_URL = ("https://commons.wikimedia.org/w/api.php"
                     "?action=query&generator=search&gsrnamespace=6"
                     f"&gsrlimit={MAX_SEARCH_RESULTS}"
                     "&prop=imageinfo&iiprop=url%7Csize&format=json"
                     "&gsrsearch=")

WIKIMEDIA_USER_AGENT = ("UniversalDownloader/2.0 "
                        "(https://github.com; contact@example.com) "
                        "Python-urllib")

MAX_DOWNLOAD_ATTEMPTS = 5
DOWNLOAD_RETRY_DELAY_SEC = 3
LOCAL_TUNNEL_PORT = 10808

def retry_sleep_seconds(n):
    return 2 * (n or 0)

YT_DLP_BINARY_NAME = "yt-dlp.exe" if os.name == "nt" else "yt-dlp"
YT_DLP_RELEASE_API_URL = "https://github.com/repos/yt-dlp/yt-dlp/releases/latest"
SPEED_GRAPH_POINTS = 80
SEARCH_PAGE_SIZE = 20

TEXT_EXTENSIONS = (
    ".txt", ".log", ".json", ".md", ".csv", ".py", ".xml", ".html",
    ".htm", ".ini", ".cfg", ".yaml", ".yml", ".srt", ".vtt", ".ass",
    ".bat", ".sh", ".js", ".css", ".cpp", ".c", ".h", ".java", ".rs",
    ".go", ".ts",
)
ARCHIVE_EXTENSIONS = (".zip", ".tar", ".tar.gz", ".tgz", ".tar.bz2", ".gz")

VIEWER_ALL_FILTER = (
    "Поддерживаемые файлы (*.mp4 *.mkv *.avi *.mov *.webm *.m4v *.flv "
    "*.ts *.wmv *.mpg *.mpeg *.3gp *.mp3 *.m4a *.aac *.opus *.ogg "
    "*.wav *.flac *.jpg *.jpeg *.png *.gif *.webp *.bmp *.tiff *.tif "
    "*.svg *.ico *.txt *.log *.json *.md *.csv *.py *.xml *.html "
    "*.ini *.cfg *.yaml *.yml *.zip *.tar *.tar.gz *.tgz *.tar.bz2 "
    "*.gz);;"
    "Видео и аудио (*.mp4 *.mkv *.avi *.mov *.webm *.mp3 *.m4a "
    "*.aac *.opus *.ogg *.wav *.flac);;"
    "Изображения (*.jpg *.jpeg *.png *.gif *.webp *.bmp *.tiff "
    "*.ico *.svg);;"
    "Текстовые файлы (*.txt *.log *.json *.md *.csv *.py *.xml "
    "*.html *.ini *.yaml *.yml);;"
    "Архивы (*.zip *.tar *.tar.gz *.tgz *.tar.bz2 *.gz);;"
    "Все файлы (*)")

ETA_RE = re.compile(r"ETA\s+(\d+:\d+(?::\d+)?)")

FFMPEG_URL_WIN = "https://github.com/BtbN/FFmpeg-Builds/releases/download/latest/ffmpeg-master-latest-win64-gpl.zip"

LLM_MODEL_URL = "https://huggingface.co/Qwen/Qwen2.5-3B-Instruct-GGUF/resolve/main/qwen2.5-3b-instruct-q4_k_m.gguf"
LLM_FILENAME = "qwen2.5-3b-instruct-q4_k_m.gguf"
WHISPER_MODEL_SIZE = "small"
SUBTITLE_LANGS = ("ru", "en")
CHUNK_CHARS = 4000

LOCAL_AI_PRESETS = [
    {
        "id": "qwen2.5-3b",
        "name": "Qwen 2.5 3B Instruct — Лёгкая и быстрая (~2.0 ГБ, от 8 ГБ ОЗУ)",
        "filename": "qwen2.5-3b-instruct-q4_k_m.gguf",
        "url": "https://huggingface.co/Qwen/Qwen2.5-3B-Instruct-GGUF/resolve/main/qwen2.5-3b-instruct-q4_k_m.gguf",
    },
    {
        "id": "gemma-3-4b",
        "name": "Google Gemma 3 4B IT — Сбалансированная (~2.5 ГБ, от 8 ГБ ОЗУ)",
        "filename": "google_gemma-3-4b-it-Q4_K_M.gguf",
        "url": "https://huggingface.co/bartowski/google_gemma-3-4b-it-GGUF/resolve/main/google_gemma-3-4b-it-Q4_K_M.gguf",
    },
    {
        "id": "gemma-3-12b",
        "name": "Google Gemma 3 12B IT — Умная для мощных ПК (~7.3 ГБ, от 16 ГБ ОЗУ)",
        "filename": "google_gemma-3-12b-it-Q4_K_M.gguf",
        "url": "https://huggingface.co/bartowski/google_gemma-3-12b-it-GGUF/resolve/main/google_gemma-3-12b-it-Q4_K_M.gguf",
    },
    {
        "id": "qwen2.5-7b",
        "name": "Qwen 2.5 7B Instruct — Золотой стандарт (~4.7 ГБ, от 12 ГБ ОЗУ)",
        "filename": "qwen2.5-7b-instruct-q4_k_m.gguf",
        "url": "https://huggingface.co/Qwen/Qwen2.5-7B-Instruct-GGUF/resolve/main/qwen2.5-7b-instruct-q4_k_m.gguf",
    },
    {
        "id": "deepseek-r1-7b",
        "name": "DeepSeek-R1 Distill Qwen 7B — Рассуждающая (~4.7 ГБ, от 12 ГБ ОЗУ)",
        "filename": "DeepSeek-R1-Distill-Qwen-7B-Q4_K_M.gguf",
        "url": "https://huggingface.co/bartowski/DeepSeek-R1-Distill-Qwen-7B-GGUF/resolve/main/DeepSeek-R1-Distill-Qwen-7B-Q4_K_M.gguf",
    },
]

WHISPER_MODELS_LIST = [
    ("tiny", "tiny — Мгновенная (~75 МБ, базовое качество)"),
    ("small", "small — Оптимальная (~460 МБ, по умолчанию)"),
    ("medium", "medium — Высокая точность (~1.5 ГБ, для мощных ПК)"),
    ("large-v3", "large-v3 — Максимальная точность (~3.0 ГБ, топ-железо)"),
]

DARK_THEME_COLORS = {
    "bg": "#1e1f22", "secondary_bg": "#2b2d31", "text": "#e0e0e0",
    "muted": "#9a9a9a", "border": "#3f4147", "accent": "#3fa63f",
}
LIGHT_THEME_COLORS = {
    "bg": "#f4f4f5", "secondary_bg": "#ffffff", "text": "#242424",
    "muted": "#666666", "border": "#d4d4d4", "accent": "#3fa63f",
}

HOLIDAY_THEMES = {
    "none": {
        "name": "Обычная (стандартная)",
        "particles": None,
    },
    "new_year": {
        "name": "Новый год и Зима (Снег)",
        "bg": "#0f1c2e",
        "secondary_bg": "#182b45",
        "text": "#e8f4fc",
        "muted": "#8ab4d8",
        "border": "#2a476e",
        "accent": "#38bdf8",
        "particles": "snow",
    },
    "halloween": {
        "name": "Хэллоуин (Тыквы и искры)",
        "bg": "#16111d",
        "secondary_bg": "#231a2e",
        "text": "#f3e8ff",
        "muted": "#a78bfa",
        "border": "#432c5c",
        "accent": "#ff6d00",
        "particles": "halloween",
    },
    "autumn": {
        "name": "Золотая осень (Листопад)",
        "bg": "#231914",
        "secondary_bg": "#33241d",
        "text": "#faedcd",
        "muted": "#d4a373",
        "border": "#5c3d2e",
        "accent": "#e67e22",
        "particles": "leaves",
    },
    "sakura": {
        "name": "Весна и Сакура (Лепестки)",
        "bg": "#241620",
        "secondary_bg": "#362030",
        "text": "#fce7f3",
        "muted": "#f472b6",
        "border": "#613352",
        "accent": "#ec4899",
        "particles": "sakura",
    },
    "matrix": {
        "name": "Кибер-режим (Матрица)",
        "bg": "#090d0b",
        "secondary_bg": "#101a14",
        "text": "#d1fae5",
        "muted": "#34d399",
        "border": "#1f4230",
        "accent": "#00e676",
        "particles": "matrix",
    },
}

PARTICLE_EFFECTS = {
    "none": "Выключено",
    "snow": "Снег (снежинки)",
    "rain": "Дождь (капли)",
    "leaves": "Осенние листья",
    "sakura": "Лепестки сакуры",
    "fireflies": "Светлячки и искры",
    "hearts": "Сердечки",
    "halloween": "Хэллоуин (тыквы и летучие мыши)",
    "matrix": "Цифровой дождь (Матрица)",
}

MAX_SETTLED_PARTICLES = 240
VISUALIZER_BARS = 28
VISUALIZER_FPS = 50
VISUALIZER_FALLOFF = 0.86
VISUALIZER_MIN_H = 0.04

FAVORITE_AUTHORS_SETTINGS_KEY = "favorite_authors"
AUTHOR_FEED_MAX_ITEMS = 10
AUTHOR_FEED_MAX_AUTHORS = 20
BROWSER_HOME_URL = "https://duckduckgo.com"
CURRENT_LANG = "ru"
DEFAULT_LANGUAGE = "ru"
LANGUAGE_NAMES = {
    "ru": "Русский",
    "en": "English",
    "de": "Deutsch",
    "fr": "Français",
    "ja": "日本語",
    "zh": "中文",
    "es": "Español",
}
STATIC_ICO_NAME = "app_icon.ico"
ICO_SIZES = (16, 32, 48, 64, 256)

class DownloadCancelledLocal(Exception):
    """Внутренний сигнал отмены загрузки, пересказа или конвертации."""
    pass

def is_generic_title(title, url=""):
    if not title:
        return True
    clean = str(title).strip()
    if not clean:
        return True
    stem = os.path.splitext(clean)[0].strip().lower()
    if stem in GENERIC_TITLES:
        return True
    if re.fullmatch(r"[\d_\-\.\s]+", stem):
        return True
    if re.fullmatch(r"[0-9a-f]{16,}", stem):
        return True
    if url:
        try:
            url_stem = os.path.splitext(
                os.path.basename(urlsplit(url).path))[0].strip().lower()
            if url_stem and stem == url_stem and url_stem in GENERIC_TITLES:
                return True
        except Exception:
            pass
    return False

def detect_media_category(preset=None, url="", info=None):
    if preset is not None:
        kind = preset.get("kind", "")
        if kind == "thumbnail":
            return "photo"
        if kind.startswith("audio"):
            return "audio"
        if kind == "video":
            return "video"
    if info:
        ext = ("." + (info.get("ext") or "").lower().lstrip("."))
        if ext in IMAGE_EXTENSIONS:
            return "photo"
        if ext in AUDIO_EXTENSIONS:
            return "audio"
        if info.get("vcodec") == "none" and info.get("acodec") not in (None, "none"):
            return "audio"
    if url:
        try:
            path_low = urlsplit(url).path.lower()
            if path_low.endswith(IMAGE_EXTENSIONS):
                return "photo"
            if path_low.endswith(AUDIO_EXTENSIONS):
                return "audio"
        except Exception:
            pass
    return "video"

def next_numbered_title(download_path, category, reserved_titles=None):
    base_name = CATEGORY_NAMES.get(category, "Видео")
    pattern = re.compile(
        rf"^{re.escape(base_name)}\s*№\s*(\d+)(?:\s*\(\d+\))?$", re.IGNORECASE)
    max_num = 0
    scan_dirs = [download_path]
    for sub in CATEGORY_NAMES.values():
        sub_path = os.path.join(download_path, sub)
        if os.path.isdir(sub_path):
            scan_dirs.append(sub_path)
    for folder in scan_dirs:
        if not os.path.isdir(folder):
            continue
        try:
            for fname in os.listdir(folder):
                stem = os.path.splitext(fname)[0].strip()
                m = pattern.match(stem)
                if m:
                    max_num = max(max_num, int(m.group(1)))
        except OSError:
            pass
    if reserved_titles:
        for t in reserved_titles:
            m = pattern.match(str(t).strip())
            if m:
                max_num = max(max_num, int(m.group(1)))
    return f"{base_name} №{max_num + 1}"

# ----------------------------------------------------------------------------
# Мультиязычность
# ----------------------------------------------------------------------------

TRANSLATIONS = {
    "ru": {
        "app_title": "Универсальный загрузчик",
        "menu_file": "Файл",
        "menu_view": "Вид",
        "menu_ai": "ИИ",
        "menu_settings": "Настройки",
        "menu_help": "Справка",
        "menu_history": "История загрузок",
        "menu_search": "Поиск медиа",
        "menu_converter": "Конвертер и редактор",
        "menu_player": "Плеер",
        "menu_favorites": "Любимые авторы",
        "menu_browser": "Браузер",
        "menu_sort_now": "Сортировать папку загрузок",
        "menu_load_txt": "Загрузить список ссылок из .txt...",
        "menu_clear_logs": "Очистить логи",
        "menu_quit": "Выход",
        "menu_dark": "Тёмная тема",
        "menu_accent": "Цвет акцента...",
        "menu_bg": "Цвет фона...",
        "menu_text_color": "Цвет текста...",
        "menu_reset_colors": "Сбросить свои цвета",
        "menu_ask_summary": "Предлагать пересказ после загрузки",
        "menu_summarize_url": "Пересказать видео по ссылке из поля",
        "menu_summarize_local": "Пересказать локальный файл с ПК...",
        "menu_auto_sort": "Автосортировка после загрузки",
        "menu_clip_watch": "Слежение за буфером обмена",
        "menu_language": "Язык интерфейса",
        "menu_about": "О программе",
        "tab_downloader": "Загрузчик",
        "tab_search": "Поиск медиа",
        "tab_converter": "Конвертер и редактор",
        "tab_player": "Плеер",
        "tab_favorites": "Любимые авторы",
        "tab_browser": "Браузер",
        "lbl_urls_group": "Ссылки для скачивания (каждая с новой строки)",
        "lbl_url_placeholder": ("Вставьте ссылку или перетащите её мышкой в это окно.\n"
                                "Можно вставить сразу несколько ссылок — по одной на строке.\n"
                                "Перетащите файл .txt — список ссылок из него подхватится сам."),
        "btn_load_txt": "Загрузить из .txt...",
        "btn_paste_clip": "+ Вставить из буфера",
        "btn_clear": "Очистить",
        "chk_playlist": "Скачивать плейлист целиком (если ссылка на плейлист)",
        "lbl_auth_group": "Авторизация (если сайт требует «подтвердите, что вы не бот»)",
        "lbl_cookies": "Куки:",
        "btn_pick_cookie": "Выбрать файл...",
        "lbl_auth_hint": "Firefox читается напрямую; для Chrome надёжнее cookies.txt",
        "lbl_path_group": "Папка сохранения",
        "btn_change_path": "Изменить...",
        "btn_open_folder": "Открыть папку",
        "btn_sort_folder": "Сортировать папку",
        "btn_history": "История",
        "btn_search": "Поиск",
        "btn_converter": "Конвертер",
        "btn_player": "Плеер",
        "btn_ai": "ИИ-пересказ ссылки",
        "btn_ai_local": "ИИ-пересказ файла с ПК",
        "btn_cancel": "Отменить",
        "btn_start": "Начать загрузку",
        "lbl_logs_group": "Логи работы",
        "btn_clear_logs": "Очистить логи",
        "status_ready": "Готов к работе",
        "status_cancel": "Загрузка отменена",
        "status_done": "Готово!",
        "status_error": "Ошибка",
        "search_group": "Поиск (без API-ключей и регистрации)",
        "search_placeholder": "Введите название песни, исполнителя, видео или картинки...",
        "search_btn": "Найти",
        "search_results_group": "Результаты поиска (двойной клик — скачать)",
        "search_download": "Скачать выбранное",
        "search_queue": "Добавить в очередь",
        "search_open_browser": "Открыть в браузере",
        "conv_files_group": "Файлы для конвертации (можно перетаскивать)",
        "conv_add_files": "Добавить файлы...",
        "conv_remove": "Убрать выбранное",
        "conv_clear_list": "Очистить список",
        "conv_settings_group": "Настройки конвертации",
        "conv_target_fmt": "Целевой формат:",
        "conv_hint_initial": "Добавьте файлы — список форматов подстроится.",
        "conv_trim": "Обрезать по времени",
        "conv_trim_start": "Начало:",
        "conv_trim_end": "Конец:",
        "conv_trim_hint": "Пустое поле = без ограничения. Формат: ММ:СС или ЧЧ:ММ:СС.",
        "conv_same_dir": "Сохранять в ту же папку, где лежит исходный файл",
        "conv_dir": "Папка:",
        "conv_pick_dir": "Выбрать...",
        "conv_run_group": "Конвертация",
        "conv_start": "Конвертировать",
        "conv_cancel": "Отменить",
        "conv_merge_check": "Объединить список в один файл (склейка)",
        "conv_merge_name": "Имя итогового файла:",
        "conv_audio_check": "Работа с аудиодорожкой",
        "conv_audio_pick": "Выбрать аудио...",
        "conv_audio_replace": "Заменить звук в видео",
        "conv_audio_mix": "Наложить поверх (микшировать)",
        "conv_volume": "Громкость звука:",
        "conv_fade": "Плавное появление и затухание звука (2 сек)",
        "fav_group": "Любимые авторы (YouTube, VK Видео, RuTube, Дзен)",
        "fav_placeholder": "Вставьте ссылку на канал или профиль автора",
        "fav_add": "Добавить автора",
        "fav_remove": "Удалить выбранного",
        "fav_refresh": "Обновить ленту",
        "fav_download": "Скачать выбранное",
        "fav_feed_group": "Последние ролики авторов",
        "fav_all": "Все авторы",
        "browser_addr": "Адрес:",
        "browser_back": "Назад",
        "browser_forward": "Вперёд",
        "browser_reload": "Обновить",
        "browser_home": "Домой",
        "browser_go": "Перейти",
        "browser_download_page": "Скачать с текущей страницы",
        "browser_unavailable": ("Встроенный браузер недоступен.\n"
                                "Установите пакет PySide6-Addons:\n"
                                "pip install PySide6-Addons"),
        "player_open": "Открыть файл...",
        "player_back5": "-5 сек",
        "player_play": "Воспроизвести",
        "player_pause": "Пауза",
        "player_stop": "Стоп",
        "player_fwd5": "+5 сек",
        "player_speed": "Скорость:",
        "player_volume": "Громкость:",
        "player_mute": "Mute",
        "player_unmute": "Unmute",
        "player_summary": "ИИ-пересказ этого файла",
        "player_no_file": "Файл не выбран",
        "player_drop_hint": "Откройте файл или перетащите его сюда",
        "quality_title": "Выбор качества",
        "quality_head": "Как скачать?",
        "quality_download": "Скачать",
        "quality_cancel": "Отмена",
        "choice_continue": "Продолжить",
        "history_title": "История загрузок",
        "history_hint": ("Последние загрузки. Двойной клик — открыть папку с файлом.\n"
                         "Кнопка ниже — открыть выбранную запись во встроенном плеере."),
        "history_open_folder": "Открыть папку",
        "history_open_player": "Открыть во встроенном плеере",
        "summary_title": "Пересказ и Чат с видео (локальный ИИ)",
        "summary_copy": "Скопировать пересказ",
        "summary_copied": "Скопировано",
        "summary_close": "Закрыть",
        "lang_dialog_title": "Выбор языка интерфейса",
        "lang_dialog_text": "Выберите язык, на котором будет говорить программа.\n"
                            "Позже его можно сменить в меню «Настройки» → «Язык интерфейса».",
        "lang_ok": "Продолжить",
        "about_title": "О программе",
    },
    "en": {
        "app_title": "Universal Downloader",
        "menu_file": "File",
        "menu_view": "View",
        "menu_ai": "AI",
        "menu_settings": "Settings",
        "menu_help": "Help",
        "menu_history": "Download history",
        "menu_search": "Media search",
        "menu_converter": "Converter & editor",
        "menu_player": "Player",
        "menu_favorites": "Favorite authors",
        "menu_browser": "Browser",
        "menu_sort_now": "Sort download folder",
        "menu_load_txt": "Load URL list from .txt...",
        "menu_clear_logs": "Clear logs",
        "menu_quit": "Quit",
        "menu_dark": "Dark theme",
        "menu_accent": "Accent color...",
        "menu_bg": "Background color...",
        "menu_text_color": "Text color...",
        "menu_reset_colors": "Reset custom colors",
        "menu_ask_summary": "Offer summary after download",
        "menu_summarize_url": "Summarize video from URL field",
        "menu_summarize_local": "Summarize local file...",
        "menu_auto_sort": "Auto-sort after download",
        "menu_clip_watch": "Watch clipboard",
        "menu_language": "Interface language",
        "menu_about": "About",
        "tab_downloader": "Downloader",
        "tab_search": "Media search",
        "tab_converter": "Converter & editor",
        "tab_player": "Player",
        "tab_favorites": "Favorite authors",
        "tab_browser": "Browser",
        "lbl_urls_group": "URLs to download (one per line)",
        "lbl_url_placeholder": ("Paste a link or drag it into this window.\n"
                                "Multiple links are allowed — one per line.\n"
                                "Drop a .txt file — its URL list will be loaded."),
        "btn_load_txt": "Load from .txt...",
        "btn_paste_clip": "+ Paste from clipboard",
        "btn_clear": "Clear",
        "chk_playlist": "Download whole playlist (if link is a playlist)",
        "lbl_auth_group": "Authentication (if the site asks to confirm you are not a bot)",
        "lbl_cookies": "Cookies:",
        "btn_pick_cookie": "Choose file...",
        "lbl_auth_hint": "Firefox is read directly; for Chrome cookies.txt is safer",
        "lbl_path_group": "Save folder",
        "btn_change_path": "Change...",
        "btn_open_folder": "Open folder",
        "btn_sort_folder": "Sort folder",
        "btn_history": "History",
        "btn_search": "Search",
        "btn_converter": "Converter",
        "btn_player": "Player",
        "btn_ai": "AI summary of URL",
        "btn_ai_local": "AI summary of local file",
        "btn_cancel": "Cancel",
        "btn_start": "Start download",
        "lbl_logs_group": "Work logs",
        "btn_clear_logs": "Clear logs",
        "status_ready": "Ready",
        "status_cancel": "Download cancelled",
        "status_done": "Done!",
        "status_error": "Error",
        "search_group": "Search (no API keys, no registration)",
        "search_placeholder": "Enter a song title, artist, video or image...",
        "search_btn": "Search",
        "search_results_group": "Search results (double-click to download)",
        "search_download": "Download selected",
        "search_queue": "Add to queue",
        "search_open_browser": "Open in browser",
        "conv_files_group": "Files to convert (drag & drop supported)",
        "conv_add_files": "Add files...",
        "conv_remove": "Remove selected",
        "conv_clear_list": "Clear list",
        "conv_settings_group": "Conversion settings",
        "conv_target_fmt": "Target format:",
        "conv_hint_initial": "Add files — the format list will adapt.",
        "conv_trim": "Trim by time",
        "conv_trim_start": "Start:",
        "conv_trim_end": "End:",
        "conv_trim_hint": "Empty field = no limit. Format: MM:SS or HH:MM:SS.",
        "conv_same_dir": "Save next to the source file",
        "conv_dir": "Folder:",
        "conv_pick_dir": "Choose...",
        "conv_run_group": "Conversion",
        "conv_start": "Convert",
        "conv_cancel": "Cancel",
        "conv_merge_check": "Merge list into one file (concatenate)",
        "conv_merge_name": "Output file name:",
        "conv_audio_check": "Audio track editing",
        "conv_audio_pick": "Choose audio...",
        "conv_audio_replace": "Replace audio in video",
        "conv_audio_mix": "Mix on top (mix)",
        "conv_volume": "Audio volume:",
        "conv_fade": "Smooth fade in/out (2 sec)",
        "fav_group": "Favorite authors (YouTube, VK Video, RuTube, Dzen)",
        "fav_placeholder": "Paste a channel or author profile link",
        "fav_add": "Add author",
        "fav_remove": "Remove selected",
        "fav_refresh": "Refresh feed",
        "fav_download": "Download selected",
        "fav_feed_group": "Latest author videos",
        "fav_all": "All authors",
        "browser_addr": "Address:",
        "browser_back": "Back",
        "browser_forward": "Forward",
        "browser_reload": "Reload",
        "browser_home": "Home",
        "browser_go": "Go",
        "browser_download_page": "Download current page",
        "browser_unavailable": ("Embedded browser is unavailable.\n"
                                "Install PySide6-Addons:\n"
                                "pip install PySide6-Addons"),
        "player_open": "Open file...",
        "player_back5": "-5 sec",
        "player_play": "Play",
        "player_pause": "Pause",
        "player_stop": "Stop",
        "player_fwd5": "+5 sec",
        "player_speed": "Speed:",
        "player_volume": "Volume:",
        "player_mute": "Mute",
        "player_unmute": "Unmute",
        "player_summary": "AI summary of this file",
        "player_no_file": "No file selected",
        "player_drop_hint": "Open a file or drop it here",
        "quality_title": "Choose quality",
        "quality_head": "How to download?",
        "quality_download": "Download",
        "quality_cancel": "Cancel",
        "choice_continue": "Continue",
        "history_title": "Download history",
        "history_hint": ("Recent downloads. Double-click to open the folder.\n"
                         "The button below opens the selected entry in the built-in player."),
        "history_open_folder": "Open folder",
        "history_open_player": "Open in built-in player",
        "summary_title": "Summary & Video Chat (local AI)",
        "summary_copy": "Copy summary",
        "summary_copied": "Copied",
        "summary_close": "Close",
        "lang_dialog_title": "Choose interface language",
        "lang_dialog_text": "Pick the language the program will speak.\n"
                            "You can change it later in «Settings» → «Interface language».",
        "lang_ok": "Continue",
        "about_title": "About",
    },
}

def set_language(code):
    global CURRENT_LANG
    if code in TRANSLATIONS:
        CURRENT_LANG = code
    return CURRENT_LANG

def get_language():
    return CURRENT_LANG

def tr(key, **kwargs):
    table = TRANSLATIONS.get(CURRENT_LANG) or TRANSLATIONS[DEFAULT_LANGUAGE]
    text = table.get(key)
    if text is None:
        text = TRANSLATIONS[DEFAULT_LANGUAGE].get(key, key)
    if kwargs:
        try:
            return text.format(**kwargs)
        except Exception:
            return text
    return text

# ----------------------------------------------------------------------------
# Пути и генерация ICO
# ----------------------------------------------------------------------------

def get_app_dir():
    if IS_FROZEN:
        return os.path.dirname(sys.executable)
    return os.path.dirname(os.path.abspath(__file__))

def get_data_dir():
    if IS_FROZEN:
        base = os.environ.get("LOCALAPPDATA") or os.path.join(
            os.path.expanduser("~"), "AppData", "Local")
        d = os.path.join(base, ORG_NAME)
    else:
        d = get_app_dir()
    try:
        os.makedirs(d, exist_ok=True)
    except OSError:
        d = tempfile.gettempdir()
    return d

def get_bin_dir():
    d = os.path.join(get_data_dir(), "bin")
    try:
        os.makedirs(d, exist_ok=True)
    except OSError:
        d = tempfile.gettempdir()
    return d

def get_ai_models_dir():
    d = os.path.join(get_data_dir(), "ai_models")
    os.makedirs(d, exist_ok=True)
    return d

def get_static_ico_path():
    return os.path.join(get_app_dir(), STATIC_ICO_NAME)

def _image_to_png_bytes(image: QImage) -> bytes:
    ba = QByteArray()
    buf = QBuffer(ba)
    buf.open(QIODevice.WriteOnly)
    image.save(buf, "PNG")
    buf.close()
    return bytes(ba)

def _write_ico(path, images):
    pngs = []
    for img in images:
        if img.isNull():
            continue
        pngs.append((img.width(), img.height(), _image_to_png_bytes(img)))
    if not pngs:
        raise RuntimeError("Нет изображений для ICO")
    n = len(pngs)
    header_size = 6 + 16 * n
    offsets = []
    offset = header_size
    for w, h, data in pngs:
        offsets.append(offset)
        offset += len(data)
    with open(path, "wb") as f:
        f.write(struct.pack("<HHH", 0, 1, n))
        for i, (w, h, data) in enumerate(pngs):
            bw = 0 if w >= 256 else w
            bh = 0 if h >= 256 else h
            f.write(struct.pack("<BBBBHHII",
                                bw, bh, 0, 0, 1, 32,
                                len(data), offsets[i]))
        for _w, _h, data in pngs:
            f.write(data)

def ensure_static_ico(path=None, accent_color="#3fa63f"):
    if path is None:
        path = get_static_ico_path()
    try:
        base_pm = QPixmap(256, 256)
        base_pm.fill(Qt.transparent)
        p = QPainter(base_pm)
        p.setRenderHint(QPainter.Antialiasing)
        p.setBrush(QColor(accent_color))
        p.setPen(Qt.NoPen)
        p.drawEllipse(8, 8, 240, 240)
        pen = QPen(QColor("white"), 24, Qt.SolidLine,
                   Qt.RoundCap, Qt.RoundJoin)
        p.setPen(pen)
        p.drawLine(128, 56, 128, 168)
        p.drawLine(76, 120, 128, 176)
        p.drawLine(128, 176, 180, 120)
        p.end()

        images = []
        for size in ICO_SIZES:
            images.append(base_pm.toImage().scaled(
                size, size, Qt.KeepAspectRatio,
                Qt.SmoothTransformation))
        os.makedirs(os.path.dirname(os.path.abspath(path)) or ".",
                    exist_ok=True)
        _write_ico(path, images)
        return path
    except Exception:
        return None

# ----------------------------------------------------------------------------
# Сетевой модуль: Прокси и локальный туннель по ссылке (vless/vmess/trojan)
# ----------------------------------------------------------------------------

def parse_tunnel_uri(uri):
    uri = (uri or "").strip()
    if not uri:
        raise ValueError("Ссылка пуста")
    low = uri.lower()
    if low.startswith("vmess://"):
        raw_b64 = uri[8:].strip()
        pad = len(raw_b64) % 4
        if pad:
            raw_b64 += "=" * (4 - pad)
        data = json.loads(
            base64.b64decode(raw_b64).decode("utf-8", errors="replace"))
        return {
            "proto": "vmess",
            "host": data.get("add", ""),
            "port": int(data.get("port") or 443),
            "uuid": data.get("id", ""),
            "net": data.get("net", "tcp"),
            "tls": data.get("tls", ""),
            "sni": data.get("sni") or data.get("host") or data.get("add", ""),
            "path": data.get("path", "/"),
        }
    parsed = urlsplit(uri)
    proto = parsed.scheme.lower()
    if proto not in ("vless", "trojan", "ss"):
        raise ValueError(
            "Поддерживаются ссылки vless://, vmess://, trojan://, ss://")
    qs = parse_qs(parsed.query)
    return {
        "proto": proto,
        "host": parsed.hostname or "",
        "port": parsed.port or 443,
        "user": unquote(parsed.username or ""),
        "password": unquote(parsed.password or ""),
        "sni": (qs.get("sni") or qs.get("peer") or [parsed.hostname or ""])[0],
        "security": (qs.get("security") or ["none"])[0],
        "type": (qs.get("type") or ["tcp"])[0],
        "pbk": (qs.get("pbk") or [""])[0],
        "sid": (qs.get("sid") or [""])[0],
        "fp": (qs.get("fp") or ["chrome"])[0],
        "path": (qs.get("path") or ["/"])[0],
    }

def build_xray_config(info, local_port=LOCAL_TUNNEL_PORT):
    proto = info["proto"]
    if proto == "vless":
        outbound = {
            "protocol": "vless",
            "settings": {
                "vnext": [{
                    "address": info["host"],
                    "port": info["port"],
                    "users": [{"id": info["user"], "encryption": "none"}],
                }]
            },
            "streamSettings": {
                "network": info.get("type", "tcp"),
                "security": info.get("security", "none"),
            },
        }
        if info.get("security") == "reality":
            outbound["streamSettings"]["realitySettings"] = {
                "serverName": info.get("sni", ""),
                "fingerprint": info.get("fp", "chrome"),
                "publicKey": info.get("pbk", ""),
                "shortId": info.get("sid", ""),
            }
        elif info.get("security") == "tls":
            outbound["streamSettings"]["tlsSettings"] = {
                "serverName": info.get("sni", ""),
            }
    elif proto == "trojan":
        outbound = {
            "protocol": "trojan",
            "settings": {
                "servers": [{
                    "address": info["host"],
                    "port": info["port"],
                    "password": info["user"],
                }]
            },
            "streamSettings": {
                "network": info.get("type", "tcp"),
                "security": "tls",
                "tlsSettings": {"serverName": info.get("sni", "")},
            },
        }
    elif proto == "vmess":
        outbound = {
            "protocol": "vmess",
            "settings": {
                "vnext": [{
                    "address": info["host"],
                    "port": info["port"],
                    "users": [{"id": info["uuid"], "alterId": 0}],
                }]
            },
            "streamSettings": {
                "network": info.get("net", "tcp"),
                "security": "tls" if info.get("tls") == "tls" else "none",
                "tlsSettings": {"serverName": info.get("sni", "")},
            },
        }
    else:
        raise ValueError("Для ss:// используйте sing-box или SOCKS5-прокси")

    return {
        "inbounds": [{
            "port": local_port,
            "listen": "127.0.0.1",
            "protocol": "socks",
            "settings": {"udp": True},
        }],
        "outbounds": [outbound],
    }

class NetworkTunnelManager:
    """Управляет прокси и локальным туннелем (xray.exe / sing-box.exe в папке bin)."""

    def __init__(self):
        self._proc = None
        self._active_proxy = ""

    def active_proxy_url(self):
        return self._active_proxy

    def find_core_binary(self):
        names = ("xray.exe", "sing-box.exe") if os.name == "nt" else ("xray", "sing-box")
        for folder in (get_bin_dir(), get_app_dir()):
            for name in names:
                cand = os.path.join(folder, name)
                if os.path.isfile(cand):
                    return cand
        for name in names:
            found = shutil.which(name)
            if found:
                return found
        return ""

    def start_manual_proxy(self, proxy_url):
        self.stop_tunnel()
        self._active_proxy = (proxy_url or "").strip()
        self._apply_qt_proxy(self._active_proxy)
        return self._active_proxy

    def start_tunnel_from_uri(self, uri):
        self.stop_tunnel()
        core = self.find_core_binary()
        if not core:
            raise RuntimeError(
                f"Не найден движок туннеля (xray.exe или sing-box.exe).\n"
                f"Положите xray.exe в папку: {get_bin_dir()}")
        info = parse_tunnel_uri(uri)
        cfg = build_xray_config(info, LOCAL_TUNNEL_PORT)
        cfg_path = os.path.join(get_bin_dir(), "tunnel_active.json")
        with open(cfg_path, "w", encoding="utf-8") as f:
            json.dump(cfg, f, indent=2)
        flags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
        self._proc = subprocess.Popen(
            [core, "run", "-c", cfg_path],
            stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
            creationflags=flags)
        time.sleep(0.5)
        if self._proc.poll() is not None:
            self._proc = None
            raise RuntimeError(
                "Движок туннеля не смог запуститься. Проверьте ссылку.")
        self._active_proxy = f"socks5://127.0.0.1:{LOCAL_TUNNEL_PORT}"
        self._apply_qt_proxy(self._active_proxy)
        return self._active_proxy

    def stop_tunnel(self):
        if self._proc is not None:
            try:
                self._proc.kill()
                self._proc.wait(timeout=2)
            except Exception:
                pass
            self._proc = None
        self._active_proxy = ""
        self._apply_qt_proxy("")

    def _apply_qt_proxy(self, proxy_url):
        if not proxy_url:
            QNetworkProxy.setApplicationProxy(
                QNetworkProxy(QNetworkProxy.NoProxy))
            return
        p = urlsplit(proxy_url)
        ptype = (QNetworkProxy.Socks5Proxy
                 if p.scheme.lower().startswith("socks")
                 else QNetworkProxy.HttpProxy)
        qp = QNetworkProxy(ptype, p.hostname or "127.0.0.1", p.port or 1080)
        if p.username:
            qp.setUser(unquote(p.username))
        if p.password:
            qp.setPassword(unquote(p.password))
        QNetworkProxy.setApplicationProxy(qp)

# ----------------------------------------------------------------------------
# Вспомогательные функции
# ----------------------------------------------------------------------------

def switch_layout(text):
    result = []
    for ch in text:
        low = ch.lower()
        if low in LAYOUT_RU:
            mapped = LAYOUT_EN[LAYOUT_RU.index(low)]
            result.append(mapped.upper() if ch.isupper() else mapped)
        else:
            result.append(ch)
    return "".join(result)


def normalize_url(raw_url):
    url = raw_url.strip()
    if not url:
        return ""
    if re.match(r"^(реез|реезы|ццц\.)", url, re.I):
        url = switch_layout(url)
    if not re.match(r"^https?://", url, re.I):
        url = "https://" + url
    return url


def _format_size(num_bytes):
    if not num_bytes or num_bytes <= 0:
        return ""
    for unit in ("Б", "КБ", "МБ", "ГБ", "ТБ"):
        if num_bytes < 1024.0 or unit == "ТБ":
            return f"~{num_bytes:.1f} {unit}" if unit != "Б" \
                else f"~{int(num_bytes)} Б"
        num_bytes /= 1024.0
    return ""


def _format_duration(seconds):
    if not seconds or seconds <= 0:
        return ""
    seconds = int(round(seconds))
    h, rem = divmod(seconds, 3600)
    m, s = divmod(rem, 60)
    if h:
        return f"{h}:{m:02d}:{s:02d}"
    return f"{m}:{s:02d}"


def parse_timecode(text):
    if not text:
        return None
    s = str(text).strip().replace(",", ".")
    if not s:
        return None
    m = re.match(r"^(?:(\d+):)?(\d{1,2}):(\d{1,2}(?:\.\d+)?)$", s)
    if not m:
        if re.fullmatch(r"\d+(?:\.\d+)?", s):
            return float(s)
        return None
    h = int(m.group(1)) if m.group(1) else 0
    mm = int(m.group(2))
    ss = float(m.group(3))
    if mm >= 60 or ss >= 60:
        return None
    return h * 3600 + mm * 60 + ss


def is_video_url(url):
    try:
        host = urlsplit(url).netloc.lower()
        if host.startswith("www."):
            host = host[4:]
        return any(host == h or host.endswith("." + h) for h in VIDEO_HOSTS)
    except Exception:
        return False


def is_direct_file_url(url):
    try:
        return urlsplit(url).path.lower().endswith(DIRECT_FILE_EXTENSIONS)
    except Exception:
        return False


def is_media_url(url):
    return is_video_url(url) or is_direct_file_url(url)


def classify_file(name):
    ext = os.path.splitext(name)[1].lower()
    if ext in VIDEO_EXTENSIONS:
        return "video"
    if ext in IMAGE_EXTENSIONS:
        return "photo"
    if ext in AUDIO_EXTENSIONS:
        return "audio"
    return None


def move_with_conflict(src, dst_dir):
    stem, ext = os.path.splitext(os.path.basename(src))
    dst = os.path.join(dst_dir, stem + ext)
    i = 1
    while os.path.exists(dst):
        dst = os.path.join(dst_dir, f"{stem} ({i}){ext}")
        i += 1
    shutil.move(src, dst)
    return dst


def unique_output_path(dst_dir, stem, ext):
    dst = os.path.join(dst_dir, stem + ext)
    i = 1
    while os.path.exists(dst):
        dst = os.path.join(dst_dir, f"{stem} ({i}){ext}")
        i += 1
    return dst


def sort_file(path, submode="category", author=""):
    cat = classify_file(os.path.basename(path))
    if not cat:
        return None
    base_dir = os.path.join(os.path.dirname(path), CATEGORY_NAMES[cat])
    if submode == "author" and author:
        safe_author = sanitize_filename(author).strip() or "Неизвестный_автор"
        dst_dir = os.path.join(base_dir, safe_author)
    elif submode == "date":
        dst_dir = os.path.join(base_dir, datetime.now().strftime("%Y-%m"))
    else:
        dst_dir = base_dir
    os.makedirs(dst_dir, exist_ok=True)
    return move_with_conflict(path, dst_dir)


def sort_folder(folder, submode="category"):
    moved, errors = [], []
    try:
        names = sorted(os.listdir(folder))
    except OSError as e:
        return moved, [f"Не удалось открыть папку: {e}"]
    for name in names:
        full = os.path.join(folder, name)
        if not os.path.isfile(full):
            continue
        try:
            dst = sort_file(full, submode=submode)
        except OSError as e:
            errors.append(f"{name}: {e}")
            continue
        if dst:
            moved.append((name, dst))
    return moved, errors


def apply_ytdlp_auth(opts, browser="нет", cookies_file=""):
    browser = browser or "нет"
    cookies_file = cookies_file or ""
    if cookies_file and os.path.isfile(cookies_file):
        opts["cookiefile"] = cookies_file
    elif browser not in NO_COOKIE_VALUES:
        opts["cookiesfrombrowser"] = (browser,)
    s = QSettings(ORG_NAME, "App")
    mode = s.value("net_mode", "direct")
    if mode == "proxy":
        p = (s.value("net_proxy_url", "") or "").strip()
        if p:
            opts["proxy"] = p
    elif mode == "tunnel":
        opts["proxy"] = f"socks5://127.0.0.1:{LOCAL_TUNNEL_PORT}"
    return opts


def read_text_file_auto(path):
    try:
        with open(path, "r", encoding="utf-8") as f:
            return f.read()
    except UnicodeDecodeError:
        with open(path, "r", encoding="cp1251", errors="replace") as f:
            return f.read()


def make_app_icon(accent_color="#3fa63f"):
    pm = QPixmap(64, 64)
    pm.fill(Qt.transparent)
    p = QPainter(pm)
    p.setRenderHint(QPainter.Antialiasing)
    p.setBrush(QColor(accent_color))
    p.setPen(Qt.NoPen)
    p.drawEllipse(2, 2, 60, 60)
    pen = QPen(QColor("white"), 6, Qt.SolidLine, Qt.RoundCap, Qt.RoundJoin)
    p.setPen(pen)
    p.drawLine(32, 14, 32, 42)
    p.drawLine(19, 30, 32, 44)
    p.drawLine(32, 44, 45, 30)
    p.end()
    return QIcon(pm)


def get_color_for_tag(tag, is_dark, default_text=None):
    if is_dark:
        return {"ERROR": "#ff6b6b", "WARN": "#e0b040",
                "DL": "#7bd67b"}.get(tag, default_text or "#cccccc")
    return {"ERROR": "#c00000", "WARN": "#b8860b",
            "DL": "#1a6b1a"}.get(tag, default_text or "#333333")


def normalize_author_url(raw_url):
    url = raw_url.strip()
    if not url:
        return ""
    if not re.match(r"^https?://", url, re.I):
        url = "https://" + url
    return url


def author_host_label(url):
    try:
        host = urlsplit(url).netloc.lower()
        if host.startswith("www."):
            host = host[4:]
    except Exception:
        host = ""
    if "youtube" in host or "youtu.be" in host:
        return "YouTube"
    if "rutube" in host:
        return "RuTube"
    if "vk" in host:
        return "VK Видео"
    if "dzen" in host:
        return "Дзен"
    return host or "Автор"


def load_favorite_authors(settings):
    raw = settings.value(FAVORITE_AUTHORS_SETTINGS_KEY, "")
    if not raw:
        return []
    try:
        data = json.loads(raw)
    except Exception:
        return []
    if not isinstance(data, list):
        return []
    result = []
    for item in data:
        if isinstance(item, dict) and item.get("url"):
            result.append({
                "title": str(item.get("title") or item["url"]),
                "url": str(item["url"]),
            })
    return result


def save_favorite_authors(settings, authors):
    settings.setValue(FAVORITE_AUTHORS_SETTINGS_KEY,
                      json.dumps(authors, ensure_ascii=False))


# ----------------------------------------------------------------------------
# Оценка примерного размера пресетов
# ----------------------------------------------------------------------------

def _best_video_size(info, max_height):
    best_size, best_h = 0, 0
    for f in info.get("formats") or []:
        h = f.get("height")
        if not h or h > max_height:
            continue
        if f.get("vcodec") in (None, "none"):
            continue
        size = f.get("filesize") or f.get("filesize_approx") or 0
        if h > best_h or (h == best_h and size > best_size):
            best_h, best_size = h, size
    return best_size


def _best_audio_size(info):
    best_size = 0
    for f in info.get("formats") or []:
        if f.get("acodec") in (None, "none"):
            continue
        size = f.get("filesize") or f.get("filesize_approx") or 0
        if size > best_size:
            best_size = size
    return best_size


def _audio_size_for_abr(info, abr):
    best_abr, best_size = None, 0
    for f in info.get("formats") or []:
        f_abr = f.get("abr")
        if not f_abr or f.get("acodec") in (None, "none"):
            continue
        f_abr = int(round(f_abr))
        if abr is not None and f_abr > abr:
            continue
        size = f.get("filesize") or f.get("filesize_approx") or 0
        if best_abr is None or f_abr > best_abr:
            best_abr, best_size = f_abr, size
    return best_size


# ----------------------------------------------------------------------------
# Движок ИИ-пересказа (локальный Whisper + GGUF Gemma / Qwen / DeepSeek)
# ----------------------------------------------------------------------------

def _vtt_to_text(data):
    text = data.decode("utf-8", errors="replace")
    lines = []
    for line in text.splitlines():
        line = line.strip()
        if not line or line == "WEBVTT" or \
                line.startswith(("NOTE", "Kind:", "Language:")):
            continue
        if "-->" in line or re.fullmatch(r"\d+", line):
            continue
        line = re.sub(r"<[^>]+>", "", line)
        line = html.unescape(line).strip()
        if not line:
            continue
        if lines and lines[-1] == line:
            continue
        lines.append(line)
    return " ".join(lines)


def fetch_subtitles_text(url, cookies_file="", browser="нет"):
    opts = {"quiet": True, "no_warnings": True, "skip_download": True,
            "noplaylist": True, "socket_timeout": 15}
    apply_ytdlp_auth(opts, browser, cookies_file)
    with yt_dlp.YoutubeDL(opts) as ydl:
        info = ydl.extract_info(url, download=False)
    title = info.get("title", "")
    for source in (info.get("subtitles") or {},
                   info.get("automatic_captions") or {}):
        for lang in SUBTITLE_LANGS:
            tracks = source.get(lang) or []
            track = next((t for t in tracks
                          if t.get("ext") in ("vtt", "srt")
                          and t.get("url")), None)
            if not track:
                continue
            try:
                req = urllib.request.Request(
                    track["url"], headers={"User-Agent": "Mozilla/5.0"})
                with urllib.request.urlopen(req, timeout=30) as resp:
                    data = resp.read()
                text = _vtt_to_text(data)
                if len(text) > 200:
                    return title, text
            except Exception:
                continue
    return title, None


def download_audio_for_transcription(url, cookies_file, browser, workdir,
                                     ffmpeg_dir=None):
    opts = {
        "outtmpl": os.path.join(workdir, "audio.%(ext)s"),
        "format": "bestaudio/best",
        "quiet": True, "no_warnings": True,
        "noplaylist": True, "socket_timeout": 30,
    }
    if ffmpeg_dir:
        opts["ffmpeg_location"] = ffmpeg_dir
    apply_ytdlp_auth(opts, browser, cookies_file)
    with yt_dlp.YoutubeDL(opts) as ydl:
        ydl.download([url])
    for name in os.listdir(workdir):
        if name.startswith("audio."):
            return os.path.join(workdir, name)
    raise RuntimeError("Не удалось скачать аудиодорожку")


def convert_to_wav(src, ffmpeg_dir, out_wav):
    cmd = [ffmpeg_exe_path(ffmpeg_dir), "-y", "-i", src,
           "-ar", "16000", "-ac", "1", "-c:a", "pcm_s16le", out_wav]
    flags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
    subprocess.run(cmd, check=True, capture_output=True, creationflags=flags)


def _clean_llm_output(text):
    if not text:
        return ""
    cleaned = re.sub(r"<think>.*?</think>", "", text, flags=re.DOTALL)
    return cleaned.strip()


def transcribe_wav(wav_path, model_dir, progress_cb, cancelled_check=None,
                   whisper_size=None):
    from faster_whisper import WhisperModel
    size = whisper_size or WHISPER_MODEL_SIZE
    model = WhisperModel(size, device="cpu",
                         compute_type="int8", download_root=model_dir)
    segments, info = model.transcribe(wav_path)
    total = max(info.duration, 1.0)
    parts = []
    for seg in segments:
        if cancelled_check and cancelled_check():
            raise DownloadCancelledLocal()
        parts.append(seg.text.strip())
        progress_cb(min(seg.end / total * 100.0, 99.0))
    return " ".join(p for p in parts if p)


def download_gguf_file(url, dest_path, log_cb, progress_cb=None,
                       cancelled_check=None):
    os.makedirs(os.path.dirname(dest_path) or ".", exist_ok=True)
    tmp = dest_path + ".part"
    try:
        req = urllib.request.Request(
            url, headers={"User-Agent": "UniversalDownloader/2.0"})
        with urllib.request.urlopen(req, timeout=60) as resp, \
                open(tmp, "wb") as f:
            total = int(resp.headers.get("Content-Length") or 0)
            done, last = 0, 0.0
            while True:
                if cancelled_check and cancelled_check():
                    raise DownloadCancelledLocal()
                chunk = resp.read(1024 * 1024)
                if not chunk:
                    break
                f.write(chunk)
                done += len(chunk)
                now = time.time()
                if now - last >= 0.5:
                    if total > 0:
                        pct = min(done / total * 100.0, 99.9)
                        if progress_cb:
                            progress_cb(pct)
                        log_cb(f"Скачивание модели: {done // 1048576} из "
                               f"{total // 1048576} МБ ({pct:.1f}%)")
                    else:
                        log_cb(f"Скачивание модели: {done // 1048576} МБ")
                    last = now
        os.replace(tmp, dest_path)
        if progress_cb:
            progress_cb(100.0)
    except DownloadCancelledLocal:
        if os.path.isfile(tmp):
            try:
                os.remove(tmp)
            except OSError:
                pass
        raise
    return dest_path


def ensure_llm_model(model_dir, log, cancelled_check=None,
                     custom_model_path="", model_url="", model_filename=""):
    if custom_model_path and os.path.isfile(custom_model_path):
        log(f"Использую локальную модель: {os.path.basename(custom_model_path)}")
        return custom_model_path
    fname = model_filename or LLM_FILENAME
    url = model_url or "https://huggingface.co/Qwen/Qwen2.5-3B-Instruct-GGUF/resolve/main/qwen2.5-3b-instruct-q4_k_m.gguf"
    path = os.path.join(model_dir, fname)
    if os.path.isfile(path) and os.path.getsize(path) > 50 * 1024 * 1024:
        log(f"Локальная модель готова: {fname}")
        return path
    log(f"Скачиваю локальную модель {fname} в папку ai_models...")
    log("Загрузка выполнится один раз, дальше нейросеть работает 100% офлайн.")
    download_gguf_file(url, path, log, cancelled_check=cancelled_check)
    log("Локальная языковая модель установлена.")
    return path


def summarize_text(text, model_path, log, cancelled_check=None,
                   n_ctx=8192, n_threads=0, style="detailed"):
    from llama_cpp import Llama
    threads = n_threads if n_threads > 0 else max(1, (os.cpu_count() or 2) - 1)
    llm = Llama(model_path=model_path,
                n_ctx=n_ctx,
                n_threads=threads,
                verbose=False)
    system = ("Ты — умный редактор. Ты точно, структурированно и без воды "
              "анализируешь расшифровки видео на русском языке.")

    style_prompts = {
        "brief": "Сделай максимально краткую выжимку (5-7 главных тезисов списком):",
        "detailed": "Сделай подробный связный пересказ. Сохрани ключевые факты, имена, термины и цифры:",
        "keypoints": "Выпиши по пунктам все главные идеи, советы и выводы из этого текста:",
    }
    prompt_prefix = style_prompts.get(style, style_prompts["detailed"])

    def ask(user_msg, max_tokens):
        out = llm.create_chat_completion(
            messages=[{"role": "system", "content": system},
                      {"role": "user", "content": user_msg}],
            max_tokens=max_tokens, temperature=0.3)
        return _clean_llm_output(out["choices"][0]["message"]["content"])

    chunks = [text[i:i + CHUNK_CHARS] for i in range(0, len(text), CHUNK_CHARS)]
    log(f"Анализирую локально ({os.path.basename(model_path)}): "
        f"{len(chunks)} частей...")
    partial = []
    for n, chunk in enumerate(chunks, 1):
        if cancelled_check and cancelled_check():
            raise DownloadCancelledLocal()
        log(f"Обработка части {n} из {len(chunks)}...")
        partial.append(ask(f"{prompt_prefix}\n\n{chunk}", 650))
    if len(partial) == 1:
        return partial[0]
    if cancelled_check and cancelled_check():
        raise DownloadCancelledLocal()
    log("Собираю итоговый документ...")
    return ask(
        f"Вот пересказы частей одного видео по порядку. Объедини их в единый "
        f"цельный текст (до 600 слов), убери повторы. {prompt_prefix}\n\n"
        + "\n\n".join(partial), 1000)


def ask_about_transcript(transcript, question, model_path, n_ctx=8192):
    from llama_cpp import Llama
    llm = Llama(model_path=model_path,
                n_ctx=n_ctx,
                n_threads=max(1, (os.cpu_count() or 2) - 1),
                verbose=False)
    context = transcript[:max(4000, n_ctx * 2)]
    out = llm.create_chat_completion(
        messages=[
            {"role": "system",
             "content": "Отвечай на вопросы пользователя строго по тексту "
                        "расшифровки видео на русском языке."},
            {"role": "user",
             "content": f"Текст видео:\n{context}\n\nВопрос: {question}"},
        ],
        max_tokens=600, temperature=0.3)
    return _clean_llm_output(out["choices"][0]["message"]["content"])


# ----------------------------------------------------------------------------
# Пресеты качества и ffmpeg
# ----------------------------------------------------------------------------

def _video_preset(label, height, size_note=""):
    fmt = (f"bestvideo[ext=mp4][height<={height}]+bestaudio[ext=m4a]/"
           f"bestvideo[height<={height}]+bestaudio/best[height<={height}]/best")
    if size_note:
        label = f"{label} {size_note}"
    return {"kind": "video", "label": label, "base": label.split(" (~")[0],
            "args": ("-f", fmt), "opts": {"format": fmt}}


def _audio_preset(label, abr, size_note=""):
    if abr is None:
        fmt = "bestaudio/best"
    else:
        fmt = f"bestaudio[abr<={abr}]/bestaudio/best"
    if size_note:
        label = f"{label} {size_note}"
    return {"kind": "audio", "label": label, "base": label.split(" (~")[0],
            "args": ("-f", fmt), "opts": {"format": fmt}}


def _mp3_preset(kbps, size_note=""):
    label = (f"Аудио — MP3 {kbps} kbps "
             f"(перекодирование, обложка вшивается)")
    if size_note:
        label = f"{label} {size_note}"
    base = label.split(" (~")[0]
    return {
        "kind": "audio",
        "label": label,
        "base": base,
        "args": ("-x", "--audio-format", "mp3",
                 "--audio-quality", f"{kbps}K",
                 "--embed-thumbnail", "--convert-thumbnails", "jpg"),
        "opts": {
            "format": "bestaudio/best",
            "writethumbnail": True,
            "postprocessors": [
                {"key": "FFmpegExtractAudio",
                 "preferredcodec": "mp3",
                 "preferredquality": str(kbps)},
                {"key": "FFmpegThumbnailsConvertor", "format": "jpg"},
                {"key": "EmbedThumbnail"},
            ],
        },
    }


def _thumbnail_preset():
    label = "Дополнительно — Только обложка / превью (макс. качество)"
    return {
        "kind": "thumbnail",
        "label": label,
        "base": label,
        "args": ("--skip-download", "--write-thumbnail",
                 "--convert-thumbnails", "jpg"),
        "opts": {
            "skip_download": True,
            "writethumbnail": True,
            "postprocessors": [
                {"key": "FFmpegThumbnailsConvertor", "format": "jpg"},
            ],
        },
    }


def _codec_display_name(fmt):
    codec = (fmt.get("acodec") or "").split(".")[0].lower()
    names = {"opus": "Opus", "mp4a": "AAC (m4a)", "mp3": "MP3",
             "vorbis": "Vorbis", "flac": "FLAC", "ec-3": "Dolby Digital",
             "ac-3": "Dolby Digital"}
    if codec in names:
        return names[codec]
    ext = (fmt.get("ext") or "").lower()
    if ext == "webm":
        return "Opus"
    if ext == "m4a":
        return "AAC (m4a)"
    return codec or ext or "?"


def build_presets(info=None):
    presets = []
    info = info or {}
    heights, fps_map = [], {}
    for f in info.get("formats") or []:
        h = f.get("height")
        if not h:
            continue
        fps = f.get("fps") or 0
        if h not in fps_map or fps > fps_map[h]:
            fps_map[h] = fps
        if h not in heights:
            heights.append(h)
    heights.sort(reverse=True)
    if heights:
        for h in heights[:MAX_VIDEO_PRESETS]:
            suffix = "60" if fps_map.get(h, 0) >= 50 else ""
            if h == heights[0]:
                label = f"{h}p{suffix} — исходное качество"
            else:
                label = f"{h}p{suffix}"
            size = _best_video_size(info, h)
            if size:
                size += _best_audio_size(info)
            note = _format_size(size)
            presets.append(_video_preset(label, h, f"({note})" if note else ""))
    else:
        presets.append(_video_preset("Лучшее качество (видео+аудио)", 4320))
        presets.append(_video_preset("1080p (Full HD)", 1080))
        presets.append(_video_preset("720p (HD)", 720))
        presets.append(_video_preset("480p", 480))
    audio_by_abr = {}
    for f in info.get("formats") or []:
        abr = f.get("abr")
        if abr and f.get("acodec") not in (None, "none"):
            abr_i = int(round(abr))
            if abr_i not in audio_by_abr:
                audio_by_abr[abr_i] = f
    if audio_by_abr:
        best_abr = max(audio_by_abr)
        for abr in sorted(audio_by_abr, reverse=True)[:MAX_AUDIO_PRESETS]:
            f = audio_by_abr[abr]
            name = _codec_display_name(f)
            if abr == best_abr:
                label = f"Аудио {abr} kbps ({name}) — исходное качество"
            else:
                label = f"Аудио {abr} kbps ({name})"
            size = _audio_size_for_abr(info, abr)
            note = _format_size(size)
            presets.append(_audio_preset(label, abr,
                                         f"({note})" if note else ""))
    else:
        presets.append(_audio_preset(
            "Только аудио — максимальное качество без перекодирования", None))
    for kbps in MP3_BITRATES:
        size = _audio_size_for_abr(info, kbps)
        note = _format_size(size)
        presets.append(_mp3_preset(kbps, f"({note})" if note else ""))
    presets.append(_thumbnail_preset())
    return presets


def find_ffmpeg_dir():
    if IS_FROZEN:
        meipass = getattr(sys, "_MEIPASS", None)
        if meipass:
            for cand in (meipass, os.path.join(meipass, "ffmpeg")):
                if os.path.isfile(os.path.join(cand, "ffmpeg.exe")) or \
                        os.path.isfile(os.path.join(cand, "ffmpeg")):
                    return cand
    app_dir = get_app_dir()
    for candidate in (app_dir,
                      os.path.join(app_dir, "ffmpeg"),
                      os.path.join(app_dir, "ffmpeg", "bin")):
        if os.path.isfile(os.path.join(candidate, "ffmpeg.exe")) or \
                os.path.isfile(os.path.join(candidate, "ffmpeg")):
            return candidate
    bin_dir = get_bin_dir()
    if os.path.isfile(os.path.join(bin_dir, "ffmpeg.exe")) or \
            os.path.isfile(os.path.join(bin_dir, "ffmpeg")):
        return bin_dir
    found = shutil.which("ffmpeg")
    if found:
        return os.path.dirname(found)
    return None


def ffmpeg_exe_path(ffmpeg_dir):
    name = "ffmpeg.exe" if os.name == "nt" else "ffmpeg"
    return os.path.join(ffmpeg_dir, name)


def ffprobe_exe_path(ffmpeg_dir):
    name = "ffprobe.exe" if os.name == "nt" else "ffprobe"
    return os.path.join(ffmpeg_dir, name)


def _ytdlp_bin_candidates():
    return [os.path.join(get_bin_dir(), YT_DLP_BINARY_NAME),
            os.path.join(get_app_dir(), "bin", YT_DLP_BINARY_NAME),
            os.path.join(get_app_dir(), YT_DLP_BINARY_NAME)]


def find_ytdlp_binary():
    for cand in _ytdlp_bin_candidates():
        if os.path.isfile(cand):
            return cand
    return shutil.which(YT_DLP_BINARY_NAME) or ""


def ytdlp_binary_version(path):
    if not path or not os.path.isfile(path):
        return ""
    try:
        flags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
        out = subprocess.run([path, "--version"], capture_output=True,
                             text=True, timeout=20, creationflags=flags)
        m = re.search(r"\d[\d.]+", out.stdout or "")
        return m.group(0) if m else (out.stdout or "").strip()
    except Exception:
        return ""


def _version_tuple(text):
    nums = re.findall(r"\d+", text or "")
    return tuple(int(x) for x in nums) if nums else (0,)


def _version_newer(latest, current):
    try:
        return _version_tuple(latest) > _version_tuple(current)
    except Exception:
        return False


def fetch_latest_ytdlp_version():
    url = "https://github.com/repos/yt-dlp/yt-dlp/releases/latest"
    req = urllib.request.Request(
        url, headers={"User-Agent": "UniversalDownloader/2.0"})
    with urllib.request.urlopen(req, timeout=15) as resp:
        data = json.loads(resp.read().decode("utf-8", errors="replace"))
    tag = (data.get("tag_name") or "").strip()
    if not tag:
        raise RuntimeError("GitHub не вернул тег последнего релиза")
    return tag


def download_ytdlp_binary(log_emit):
    name = ("yt-dlp.exe" if os.name == "nt"
            else "yt-dlp_macos" if sys.platform == "darwin" else "yt-dlp")
    url = f"https://github.com/yt-dlp/yt-dlp/releases/latest/download/{name}"
    bin_dir = get_bin_dir()
    target = os.path.join(bin_dir, YT_DLP_BINARY_NAME)
    log_emit(f"Скачиваю {name} с GitHub (последний релиз)...", "DL")
    tmp = target + ".part"
    req = urllib.request.Request(
        url, headers={"User-Agent": "UniversalDownloader/2.0"})
    with urllib.request.urlopen(req, timeout=60) as resp, \
            open(tmp, "wb") as f:
        while True:
            chunk = resp.read(1024 * 1024)
            if not chunk:
                break
            f.write(chunk)
    if os.name != "nt":
        os.chmod(tmp, 0o755)
    os.replace(tmp, target)
    ver = ytdlp_binary_version(target)
    log_emit(f"yt-dlp {ver or 'установлен'}: {target}", "DL")
    return target


def download_ffmpeg(app_dir_unused, log_emit):
    if os.name != "nt":
        raise RuntimeError(
            "ffmpeg не найден. Установите: "
            "sudo apt install ffmpeg (Linux) или brew install ffmpeg (macOS).")
    bin_dir = get_bin_dir()
    log_emit("ffmpeg не найден — скачиваю (один раз, ~90 МБ)...", "WARN")
    zip_path = os.path.join(tempfile.gettempdir(),
                            "ffmpeg-latest-win64-gpl.zip")
    url = "https://github.com/BtbN/FFmpeg-Builds/releases/download/latest/ffmpeg-master-latest-win64-gpl.zip"
    try:
        req = urllib.request.Request(
            url, headers={"User-Agent": "Mozilla/5.0"})
        with urllib.request.urlopen(req, timeout=60) as resp, \
                open(zip_path, "wb") as f:
            done, last_logged = 0, 0
            while True:
                chunk = resp.read(1024 * 1024)
                if not chunk:
                    break
                f.write(chunk)
                done += len(chunk)
                if done - last_logged >= 20 * 1024 * 1024:
                    log_emit(f"ffmpeg: скачано {done // (1024 * 1024)} МБ",
                             "DL")
                    last_logged = done
        with zipfile.ZipFile(zip_path) as zf:
            for info in zf.infolist():
                base = os.path.basename(info.filename)
                if base.lower() in ("ffmpeg.exe", "ffprobe.exe"):
                    with zf.open(info) as src, \
                            open(os.path.join(bin_dir, base), "wb") as dst:
                        shutil.copyfileobj(src, dst, length=1024 * 1024)
    except Exception as e:
        raise RuntimeError(
            f"Не удалось скачать ffmpeg ({e}). Скачайте его вручную с "
            "github.com и положите ffmpeg.exe рядом с программой.")
    try:
        os.remove(zip_path)
    except OSError:
        pass
    log_emit(f"ffmpeg установлен в {bin_dir}. "
             "Дальше будет использоваться автоматически.", "DL")
    return bin_dir


def probe_media_duration(path, ffmpeg_dir):
    if not ffmpeg_dir:
        return None
    exe = ffprobe_exe_path(ffmpeg_dir)
    if not os.path.isfile(exe):
        return None
    flags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
    try:
        out = subprocess.run(
            [exe, "-v", "error", "-show_entries", "format=duration",
             "-of", "default=noprint_wrappers=1:nokey=1", path],
            capture_output=True, text=True, timeout=30, creationflags=flags)
        return float(out.stdout.strip())
    except Exception:
        return None


def generate_contact_sheet(video_path, ffmpeg_dir):
    """Создаёт превью-раскадровку 4x4 (16 кадров) для видеофайла."""
    if not os.path.isfile(video_path):
        raise RuntimeError("Видеофайл не найден")
    dur = probe_media_duration(video_path, ffmpeg_dir) or 30.0
    interval = max(1.0, dur / 16.0)
    out_dir = os.path.dirname(video_path)
    stem = os.path.splitext(os.path.basename(video_path))[0]
    dst = unique_output_path(out_dir, f"{stem}_storyboard_4x4", ".jpg")
    exe = ffmpeg_exe_path(ffmpeg_dir)
    vf = f"fps=1/{interval:.3f},scale=320:-1,tile=4x4"
    cmd = [exe, "-y", "-i", video_path, "-frames:v", "1", "-vf", vf,
           "-q:v", "3", dst]
    flags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
    subprocess.run(cmd, check=True, capture_output=True, creationflags=flags)
    if not os.path.isfile(dst):
        raise RuntimeError("Не удалось создать раскадровку")
    return dst


def build_ffmpeg_args(fmt):
    if fmt == "jpg":
        return (["-filter_complex",
                 "[0]format=rgba[fg];color=white[bg];"
                 "[bg][fg]scale2ref[bg2][fg2];[bg2][fg2]overlay"],
                ["-q:v", "2"], [])
    if fmt == "png":
        return ["-vf", "format=rgba"], [], []
    if fmt == "webp":
        return ["-vf", "format=rgba"], ["-c:v", "libwebp", "-q:v", "85"], []
    if fmt == "bmp":
        return [], [], []
    if fmt == "ico":
        return (["-vf", "scale=256:256:force_original_aspect_ratio=decrease"],
                [], [])
    if fmt in ("mp3_320", "mp3_192"):
        kbps = "320k" if fmt == "mp3_320" else "192k"
        return ["-vn"], ["-c:a", "libmp3lame", "-b:a", kbps], []
    if fmt == "m4a":
        return ["-vn"], ["-c:a", "aac", "-b:a", "192k"], []
    if fmt == "wav":
        return ["-vn"], ["-c:a", "pcm_s16le"], []
    if fmt == "flac":
        return ["-vn"], ["-c:a", "flac"], []
    if fmt == "ogg":
        return ["-vn"], ["-c:a", "libvorbis", "-q:a", "6"], []
    if fmt == "mp4":
        return ([], ["-c:v", "libx264", "-crf", "21", "-preset", "veryfast",
                     "-pix_fmt", "yuv420p", "-c:a", "aac", "-b:a", "192k",
                     "-movflags", "+faststart"], [])
    if fmt == "mkv":
        return ([], ["-c:v", "libx264", "-crf", "21", "-preset", "veryfast",
                     "-c:a", "aac", "-b:a", "192k"], [])
    if fmt == "webm":
        return ([], ["-c:v", "libvpx-vp9", "-crf", "34", "-b:v", "0",
                     "-c:a", "libopus", "-b:a", "128k"], [])
    if fmt == "gif":
        return (["-filter_complex",
                 "fps=15,scale=480:-1:flags=lanczos,"
                 "split[s0][s1];[s0]palettegen[p];[s1][p]paletteuse"],
                [], [])
    if fmt == "mp4_small":
        return (["-vf", "scale='min(1280,iw)':-2"],
                ["-c:v", "libx264", "-crf", "26", "-preset", "veryfast",
                 "-pix_fmt", "yuv420p", "-c:a", "aac", "-b:a", "128k",
                 "-movflags", "+faststart"], [])
    if fmt == "mp4_vertical":
        filter_complex = (
            "[0:v]scale=1080:1920:force_original_aspect_ratio=increase,"
            "crop=1080:1920,boxblur=20:5[bg];"
            "[0:v]scale=1080:1920:force_original_aspect_ratio=decrease[fg];"
            "[bg][fg]overlay=(W-w)/2:(H-h)/2,setsar=1")
        return (["-filter_complex", filter_complex],
                ["-c:v", "libx264", "-crf", "22", "-preset", "veryfast",
                 "-pix_fmt", "yuv420p", "-c:a", "aac", "-b:a", "192k",
                 "-movflags", "+faststart"], [])
    raise RuntimeError(f"Неизвестный формат конвертации: {fmt}")


def parse_ffmpeg_out_time(line):
    if not line.startswith("out_time="):
        return None
    val = line.split("=", 1)[1].strip()
    m = re.match(r"^(-)?(\d+):(\d+):(\d+(?:\.\d+)?)$", val)
    if not m:
        return None
    sign = -1.0 if m.group(1) else 1.0
    return sign * (int(m.group(2)) * 3600 + int(m.group(3)) * 60 +
                   float(m.group(4)))


# ----------------------------------------------------------------------------
# Праздничный оверлей и физика частиц (коллизии с кнопками + разгребание мышкой)
# ----------------------------------------------------------------------------

class SeasonalOverlayWidget(QWidget):
    """Прозрачный слой поверх окна: снег, дождь, листья + физика коллизий с кнопками и курсором."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setAttribute(Qt.WA_TransparentForMouseEvents, True)
        self.setAttribute(Qt.WA_NoSystemBackground, True)
        self.setAttribute(Qt.WA_TranslucentBackground, True)
        self._effect = "none"
        self._count = 45
        self._physics_enabled = False
        self._particles = []
        self._settled = []
        self._colliders = []
        self._last_mouse = None
        self._tick_counter = 0

        self._timer = QTimer(self)
        self._timer.setInterval(33)
        self._timer.timeout.connect(self._step)

    def set_physics_enabled(self, enabled):
        self._physics_enabled = bool(enabled)
        if not self._physics_enabled:
            self._settled.clear()
            self._colliders.clear()
        else:
            self._scan_colliders()

    def clear_settled(self):
        self._settled.clear()
        self.update()

    def set_effect(self, effect_key, count=None):
        if count is not None:
            self._count = max(10, min(150, int(count)))
        if effect_key not in PARTICLE_EFFECTS:
            effect_key = "none"
        self._effect = effect_key
        self._settled.clear()
        if effect_key == "none":
            self._timer.stop()
            self._particles = []
            self.hide()
            return
        self._init_particles()
        if self._physics_enabled:
            self._scan_colliders()
        self.show()
        self.raise_()
        if not self._timer.isActive():
            self._timer.start()

    def set_density(self, count):
        self._count = max(10, min(150, int(count)))
        if self._effect != "none":
            self._init_particles()

    def _scan_colliders(self):
        parent = self.parentWidget()
        if parent is None:
            return
        root = parent.tabs.currentWidget() if getattr(parent, "tabs", None) is not None else parent
        if root is None:
            return
        rects = []
        target_types = (QPushButton, QLineEdit, QComboBox, QProgressBar)
        for w in root.findChildren(QWidget):
            if not isinstance(w, target_types) or not w.isVisible():
                continue
            if w.width() < 30 or w.height() < 16:
                continue
            top_left = w.mapTo(parent, w.rect().topLeft())
            r = QRect(top_left.x(), top_left.y(), w.width(), w.height())
            if r.top() > 35 and r.bottom() < self.height() - 10:
                rects.append(r)
        self._colliders = rects

    def _init_particles(self):
        w = max(self.width(), 800)
        h = max(self.height(), 600)
        self._particles = [self._spawn(w, h, random_y=True) for _ in range(self._count)]

    def _spawn(self, w, h, random_y=False):
        y = random.uniform(-20, h) if random_y else random.uniform(-40, -5)
        x = random.uniform(0, w)
        eff = self._effect
        if eff == "rain":
            return {
                "x": x, "y": y,
                "vx": random.uniform(-1.5, -0.8),
                "vy": random.uniform(11.0, 17.0),
                "size": random.uniform(10.0, 18.0),
                "phase": 0.0, "rot": 0.0, "vrot": 0.0,
                "color": QColor(135, 206, 250, random.randint(90, 170)),
                "char": "", "can_settle": False,
            }
        if eff == "fireflies":
            return {
                "x": x, "y": random.uniform(0, h),
                "vx": random.uniform(-0.7, 0.7),
                "vy": random.uniform(-0.8, 0.3),
                "size": random.uniform(3.0, 6.5),
                "phase": random.uniform(0, math.tau),
                "rot": 0.0, "vrot": 0.0,
                "color": random.choice([
                    QColor(255, 223, 100, 190),
                    QColor(170, 255, 130, 180),
                ]),
                "char": "", "can_settle": False,
            }
        if eff == "leaves":
            col = random.choice([
                QColor(230, 126, 34, 220),
                QColor(211, 84, 0, 220),
                QColor(241, 196, 15, 220),
                QColor(192, 57, 43, 210),
            ])
            return {
                "x": x, "y": y,
                "vx": random.uniform(-0.8, 0.8),
                "vy": random.uniform(1.6, 3.4),
                "size": random.uniform(7.0, 12.0),
                "phase": random.uniform(0, math.tau),
                "rot": random.uniform(0, 360),
                "vrot": random.uniform(-3.0, 3.0),
                "color": col, "char": "", "can_settle": True,
            }
        if eff == "sakura":
            col = random.choice([
                QColor(255, 183, 197, 225),
                QColor(255, 148, 178, 215),
                QColor(255, 214, 224, 230),
            ])
            return {
                "x": x, "y": y,
                "vx": random.uniform(-0.6, 1.0),
                "vy": random.uniform(1.2, 2.6),
                "size": random.uniform(6.0, 10.5),
                "phase": random.uniform(0, math.tau),
                "rot": random.uniform(0, 360),
                "vrot": random.uniform(-2.5, 2.5),
                "color": col, "char": "", "can_settle": True,
            }
        if eff == "hearts":
            return {
                "x": x, "y": y,
                "vx": random.uniform(-0.4, 0.4),
                "vy": random.uniform(1.2, 2.5),
                "size": random.uniform(10.0, 15.0),
                "phase": random.uniform(0, math.tau),
                "rot": 0.0, "vrot": 0.0,
                "color": random.choice([
                    QColor(233, 30, 99, 205),
                    QColor(255, 82, 119, 205),
                ]),
                "char": "♥", "can_settle": True,
            }
        if eff == "halloween":
            return {
                "x": x, "y": y,
                "vx": random.uniform(-0.9, 0.9),
                "vy": random.uniform(1.4, 3.0),
                "size": random.uniform(12.0, 17.0),
                "phase": random.uniform(0, math.tau),
                "rot": 0.0, "vrot": 0.0,
                "color": QColor(255, 140, 0, 220),
                "char": random.choice(["🎃", "🦇", "✨"]),
                "can_settle": True,
            }
        if eff == "matrix":
            return {
                "x": x, "y": y,
                "vx": 0.0,
                "vy": random.uniform(4.0, 8.5),
                "size": random.uniform(11.0, 15.0),
                "phase": 0.0, "rot": 0.0, "vrot": 0.0,
                "color": QColor(0, 230, 118, random.randint(110, 210)),
                "char": random.choice("01アイウエオカキクケコ#$%"),
                "can_settle": False,
            }
        return {
            "x": x, "y": y,
            "vx": random.uniform(-0.4, 0.4),
            "vy": random.uniform(1.1, 2.8),
            "size": random.uniform(3.5, 7.0),
            "phase": random.uniform(0, math.tau),
            "rot": 0.0, "vrot": 0.0,
            "color": QColor(255, 255, 255, random.randint(160, 240)),
            "char": "", "can_settle": True,
        }

    def _step(self):
        w = self.width()
        h = self.height()
        if w <= 0 or h <= 0:
            return

        self._tick_counter += 1
        if self._physics_enabled and self._tick_counter % 90 == 0:
            self._scan_colliders()

        mouse_pos = None
        mouse_vx = 0.0
        if self._physics_enabled and self.isVisible():
            gp = QCursor.pos()
            lp = self.mapFromGlobal(gp)
            if self.rect().contains(lp):
                mouse_pos = lp
                if self._last_mouse is not None:
                    mouse_vx = max(-12.0, min(12.0, (lp.x() - self._last_mouse.x()) * 0.5))
                self._last_mouse = lp

        if self._physics_enabled and mouse_pos is not None and self._settled:
            mx, my = mouse_pos.x(), mouse_pos.y()
            kept = []
            for sp in self._settled:
                dx = sp["x"] - mx
                dy = sp["y"] - my
                if dx * dx + dy * dy < 48 * 48:
                    sp["vx"] = (dx * 0.35) + mouse_vx * 0.8 + random.uniform(-3.5, 3.5)
                    sp["vy"] = random.uniform(-5.5, -2.0)
                    sp["cooldown"] = 180
                    self._particles.append(sp)
                else:
                    kept.append(sp)
            self._settled = kept

        for i, p in enumerate(self._particles):
            p["phase"] += 0.06
            if p.get("cooldown", 0) > 0:
                p["cooldown"] -= 1
                p["vy"] += 0.15

            sway = math.sin(p["phase"]) * 0.65 if self._effect not in ("rain", "matrix") else 0.0

            if self._physics_enabled and mouse_pos is not None:
                dx = p["x"] - mouse_pos.x()
                dy = p["y"] - mouse_pos.y()
                if dx * dx + dy * dy < 55 * 55:
                    p["vx"] = (2.5 if dx >= 0 else -2.5) + mouse_vx * 0.5
                    p["vy"] = max(1.5, p["vy"])
                    p["cooldown"] = 150

            prev_y = p["y"]
            p["x"] += p["vx"] + sway
            p["y"] += p["vy"]
            p["rot"] += p["vrot"]

            settled_now = False
            if (self._physics_enabled and p.get("can_settle")
                    and p.get("cooldown", 0) == 0 and p["vy"] > 0 and self._colliders):
                px, py = p["x"], p["y"]
                for r in self._colliders:
                    if r.left() + 4 <= px <= r.right() - 4:
                        if prev_y <= r.top() + 2 and py >= r.top() - 2:
                            if random.random() < 0.38:
                                p["y"] = r.top() - random.uniform(0.0, 2.5)
                                p["vx"] = 0.0
                                p["vy"] = 0.0
                                self._settled.append(p)
                                if len(self._settled) > MAX_SETTLED_PARTICLES:
                                    self._settled.pop(0)
                                self._particles[i] = self._spawn(w, h, random_y=False)
                                settled_now = True
                            break

            if settled_now:
                continue

            if self._effect == "fireflies":
                if p["y"] < -10 or p["y"] > h + 10 or p["x"] < -10 or p["x"] > w + 10:
                    self._particles[i] = self._spawn(w, h, random_y=True)
            else:
                if p["y"] > h + 20:
                    self._particles[i] = self._spawn(w, h, random_y=False)
                elif p["x"] < -20:
                    p["x"] = w + 10
                elif p["x"] > w + 20:
                    p["x"] = -10

        self.update()

    def _draw_one(self, p, item):
        x, y, sz = item["x"], item["y"], item["size"]
        col = item["color"]
        if self._effect == "rain":
            p.setPen(QPen(col, 1.4))
            p.drawLine(int(x), int(y), int(x - 2), int(y + sz))
        elif self._effect in ("leaves", "sakura"):
            p.save()
            p.translate(x, y)
            p.rotate(item["rot"])
            p.setPen(Qt.NoPen)
            p.setBrush(col)
            p.drawEllipse(int(-sz / 2), int(-sz / 4), int(sz), int(sz * 0.55))
            p.restore()
        elif self._effect in ("hearts", "halloween", "matrix"):
            p.setPen(col)
            f = p.font()
            f.setPixelSize(int(sz))
            p.setFont(f)
            p.drawText(int(x), int(y), item["char"])
        elif self._effect == "fireflies":
            glow = QColor(col)
            glow.setAlpha(int(100 + 110 * math.sin(item["phase"])))
            p.setPen(Qt.NoPen)
            p.setBrush(glow)
            p.drawEllipse(int(x - sz), int(y - sz), int(sz * 2), int(sz * 2))
        else:
            p.setPen(Qt.NoPen)
            p.setBrush(col)
            p.drawEllipse(int(x), int(y), int(sz), int(sz))

    def paintEvent(self, event):
        if self._effect == "none":
            return
        if not self._particles and not self._settled:
            return
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing, True)
        for item in self._settled:
            self._draw_one(p, item)
        for item in self._particles:
            self._draw_one(p, item)
        p.end()


# ----------------------------------------------------------------------------
# Аудиовизуализатор и график скорости
# ----------------------------------------------------------------------------

class AudioVisualizerWidget(QWidget):
    """Столбчатый аудиовизуализатор (эквалайзер) на QPainter."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setMinimumHeight(140)
        self.setAttribute(Qt.WA_OpaquePaintEvent, False)
        self._accent_color = QColor("#3fa63f")
        self._playing = False
        self._volume = 0.7
        self._levels = [VISUALIZER_MIN_H] * VISUALIZER_BARS
        self._phases = [i * 0.37 for i in range(VISUALIZER_BARS)]
        self._tick = 0
        self._buffer_output = None
        self._use_buffer = False
        self._timer = QTimer(self)
        self._timer.setInterval(int(1000 / VISUALIZER_FPS))
        self._timer.timeout.connect(self._on_tick)

    def set_accent_color(self, color):
        c = QColor(color) if not isinstance(color, QColor) else color
        if c.isValid():
            self._accent_color = c
            self.update()

    def attach_audio_buffer(self, player):
        if QAudioBufferOutput is None:
            return False
        try:
            self._buffer_output = QAudioBufferOutput(self)
            self._buffer_output.audioBufferReceived.connect(
                self._on_audio_buffer)
            player.setAudioBufferOutput(self._buffer_output)
            self._use_buffer = True
            return True
        except Exception:
            self._buffer_output = None
            self._use_buffer = False
            return False

    def set_playing(self, playing):
        self._playing = bool(playing)
        if not self._timer.isActive():
            self._timer.start()

    def set_volume(self, value_0_100):
        try:
            self._volume = max(0.0, min(1.0, float(value_0_100) / 100.0))
        except (TypeError, ValueError):
            self._volume = 0.7

    def stop(self):
        self._playing = False
        if self._timer.isActive():
            self._timer.stop()
        self._levels = [VISUALIZER_MIN_H] * VISUALIZER_BARS
        self.update()

    def _on_audio_buffer(self, buffer):
        try:
            raw_ptr = buffer.constData()
            if not raw_ptr:
                return
            data = bytes(raw_ptr)
        except Exception:
            return
        try:
            fmt = buffer.format()
            bps = max(1, fmt.bytesPerSample())
            is_float = "Float" in str(fmt.sampleFormat())
        except Exception:
            bps, is_float = 2, False
        n = len(data) // bps
        if n < 64:
            return
        try:
            win_n = 256
            step_read = max(1, n // win_n)
            if is_float and bps == 4:
                samples = [
                    max(-1.0, min(1.0, struct.unpack_from("<f", data, i * step_read * 4)[0]))
                    for i in range(win_n)
                ]
            else:
                samples = [
                    struct.unpack_from("<h", data, i * step_read * 2)[0] / 32768.0
                    for i in range(win_n)
                ]
            windowed = [
                samples[i] * (0.5 - 0.5 * math.cos(math.tau * i / (win_n - 1)))
                for i in range(win_n)
            ]
            new_levels = []
            for b in range(VISUALIZER_BARS):
                frac = b / max(1, VISUALIZER_BARS - 1)
                freq_bin = int(1 + (frac ** 1.7) * (win_n // 2 - 2))
                w = math.tau * freq_bin / win_n
                cos_w = math.cos(w)
                sin_w = math.sin(w)
                re_val = 0.0
                im_val = 0.0
                c, s = 1.0, 0.0
                for x in windowed:
                    re_val += x * c
                    im_val -= x * s
                    c, s = c * cos_w - s * sin_w, s * cos_w + c * sin_w
                mag = math.hypot(re_val, im_val) / (win_n * 0.25)
                boost = 0.7 + 1.8 * frac
                level = min(1.0, (mag * boost) ** 0.75)
                new_levels.append(level)
            for i, lvl in enumerate(new_levels):
                cur = self._levels[i]
                target = max(lvl, VISUALIZER_MIN_H)
                self._levels[i] = (target if target > cur
                                   else cur * VISUALIZER_FALLOFF)
            self.update()
        except Exception:
            return

    def _on_tick(self):
        self._tick += 1
        if not self._playing and all(v <= VISUALIZER_MIN_H + 0.005 for v in self._levels):
            self._timer.stop()
            return
        if self._use_buffer:
            for i in range(len(self._levels)):
                self._levels[i] *= VISUALIZER_FALLOFF
                if self._levels[i] < VISUALIZER_MIN_H:
                    self._levels[i] = VISUALIZER_MIN_H
            self.update()
            return
        amp = 0.85 if self._playing else 0.10
        base = 0.25 + 0.35 * self._volume
        for i in range(VISUALIZER_BARS):
            if self._playing:
                ph = self._phases[i] + self._tick * 0.09
                w1 = math.sin(ph) * 0.5 + 0.5
                w2 = math.sin(ph * 1.7 + 1.3) * 0.5 + 0.5
                w3 = math.sin(ph * 0.6 + 2.1) * 0.5 + 0.5
                center = 1.0 - abs(i - VISUALIZER_BARS / 2) / (
                        VISUALIZER_BARS / 2)
                target = base * (0.55 * w1 + 0.30 * w2 + 0.15 * w3) * \
                         (0.6 + 0.4 * center) * amp * 1.7
            else:
                target = VISUALIZER_MIN_H
            target = max(VISUALIZER_MIN_H, min(1.0, target))
            if target > self._levels[i]:
                self._levels[i] = target
            else:
                self._levels[i] = (self._levels[i] * VISUALIZER_FALLOFF
                                   + target * (1 - VISUALIZER_FALLOFF))
        self.update()

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing, True)
        w = self.width()
        h = self.height()
        if w <= 0 or h <= 0:
            return
        bg = QColor(self._accent_color)
        bg.setAlpha(18)
        p.fillRect(0, 0, w, h, bg)
        gap = max(2, w // (VISUALIZER_BARS * 6))
        total_gaps = gap * (VISUALIZER_BARS - 1)
        bar_w = max(2, (w - total_gaps - 8) / VISUALIZER_BARS)
        base_y = h - 6
        max_h = h - 16
        accent = QColor(self._accent_color)
        for i in range(VISUALIZER_BARS):
            level = self._levels[i]
            bar_h = int(level * max_h)
            if bar_h < 2:
                bar_h = 2
            x = 4 + i * (bar_w + gap)
            y = base_y - bar_h
            col_top = QColor(accent)
            col_top.setAlpha(230)
            col_bottom = QColor(accent)
            col_bottom.setAlpha(120)
            p.setPen(Qt.NoPen)
            p.setBrush(col_bottom)
            p.drawRect(int(x), int(y + bar_h * 0.5),
                       int(bar_w), int(bar_h * 0.5))
            p.setBrush(col_top)
            p.drawRect(int(x), int(y), int(bar_w), int(bar_h * 0.5))
            radius = min(bar_w / 2, 6)
            p.drawEllipse(int(x), int(y - radius),
                          int(bar_w), int(radius * 2))
        p.end()


class SpeedGraphWidget(QWidget):
    """График скорости скачивания."""

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setMinimumHeight(90)
        self._accent_color = QColor("#3fa63f")
        self._history = []
        self._current = 0.0
        self._peak = 0.0

    def set_accent_color(self, color):
        c = color if isinstance(color, QColor) else QColor(color)
        if c.isValid():
            self._accent_color = c
            self.update()

    def add_sample(self, mbps):
        try:
            mbps = max(0.0, float(mbps))
        except (TypeError, ValueError):
            return
        self._current = mbps
        self._peak = max(self._peak, mbps)
        self._history.append(mbps)
        if len(self._history) > SPEED_GRAPH_POINTS:
            self._history = self._history[-SPEED_GRAPH_POINTS:]
        self.update()

    def clear(self):
        self._history = []
        self._current = 0.0
        self._peak = 0.0
        self.update()

    def paintEvent(self, event):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        w, h = self.width(), self.height()
        pad_top, pad_bottom = 24, 6
        plot_h = max(10, h - pad_top - pad_bottom)
        grid = QColor(127, 127, 127, 55)
        p.setPen(QPen(grid, 1))
        for frac in (0.0, 0.25, 0.5, 0.75, 1.0):
            y = pad_top + plot_h * frac
            p.drawLine(0, int(y), w, int(y))
        for frac in (0.0, 0.25, 0.5, 0.75, 1.0):
            x = int(w * frac)
            p.drawLine(x, pad_top, x, pad_top + plot_h)
        top = max(self._peak, 1.0)
        if self._history:
            step = w / max(SPEED_GRAPH_POINTS - 1, 1)
            x0 = w - (len(self._history) - 1) * step
            pts = []
            for i, v in enumerate(self._history):
                pts.append((x0 + i * step,
                            pad_top + plot_h * (1.0 - min(v / top, 1.0))))
            path = QPainterPath()
            path.moveTo(pts[0][0], pts[0][1])
            for i in range(1, len(pts)):
                path.quadTo(pts[i - 1][0], pts[i - 1][1],
                            (pts[i - 1][0] + pts[i][0]) / 2.0,
                            (pts[i - 1][1] + pts[i][1]) / 2.0)
            path.lineTo(pts[-1][0], pts[-1][1])
            fill = QPainterPath(path)
            fill.lineTo(pts[-1][0], pad_top + plot_h)
            fill.lineTo(pts[0][0], pad_top + plot_h)
            fill.closeSubpath()
            fill_color = QColor(self._accent_color)
            fill_color.setAlpha(70)
            p.setPen(Qt.NoPen)
            p.setBrush(fill_color)
            p.drawPath(fill)
            p.setPen(QPen(self._accent_color, 2))
            p.setBrush(Qt.NoBrush)
            p.drawPath(path)
        p.setPen(self.palette().color(QPalette.WindowText))
        p.drawText(6, 17, f"Сейчас: {self._current:.2f} МБ/с")
        label = f"Пик: {self._peak:.2f} МБ/с"
        p.drawText(w - p.fontMetrics().horizontalAdvance(label) - 6,
                   17, label)
        p.end()


# ----------------------------------------------------------------------------
# Встроенный плеер (скриншоты, раскадровка 4x4, повтор A-B, безопасный выход из фуллскрина)
# ----------------------------------------------------------------------------

class MediaPlayerWidget(QWidget):
    summaryRequested = Signal(str)

    def __init__(self, parent=None):
        super().__init__(parent)
        self.setAcceptDrops(True)
        self._current_file = ""
        self._is_video = False
        self._duration_ms = 0
        self._suppress_slider = False
        self._fullscreen = False
        self._accent_color = "#3fa63f"
        self._parent_hint = None
        self._loop_a_ms = None
        self._loop_b_ms = None

        self.player = QMediaPlayer(self)
        self.audio_output = QAudioOutput(self)
        self.player.setAudioOutput(self.audio_output)
        self.audio_output.setVolume(0.7)

        self.video_widget = QVideoWidget(self)
        self.video_widget.setMinimumHeight(220)
        self.player.setVideoOutput(self.video_widget)

        self.audio_screen = QWidget(self)
        audio_layout = QVBoxLayout(self.audio_screen)
        audio_layout.setContentsMargins(10, 10, 10, 10)
        self.track_title = QLabel(tr("player_no_file"))
        self.track_title.setAlignment(Qt.AlignCenter)
        self.track_title.setStyleSheet("font-size: 14pt; font-weight: bold;")
        self.track_meta = QLabel(tr("player_drop_hint"))
        self.track_meta.setAlignment(Qt.AlignCenter)
        self.track_meta.setStyleSheet("color: gray;")
        audio_layout.addWidget(self.track_title)
        audio_layout.addWidget(self.track_meta)
        self.visualizer = AudioVisualizerWidget(self.audio_screen)
        audio_layout.addWidget(self.visualizer, 1)

        root = QVBoxLayout(self)
        root.setContentsMargins(0, 0, 0, 0)
        bar = QHBoxLayout()
        self.btn_open = QPushButton(tr("player_open"))
        self.btn_open.clicked.connect(self._open_file_dialog)
        bar.addWidget(self.btn_open)

        self.btn_back5 = QPushButton(tr("player_back5"))
        self.btn_back5.clicked.connect(lambda: self._seek_rel(-5000))
        bar.addWidget(self.btn_back5)

        self.btn_play = QPushButton(tr("player_play"))
        self.btn_play.clicked.connect(self._toggle_play)
        bar.addWidget(self.btn_play)

        self.btn_stop = QPushButton(tr("player_stop"))
        self.btn_stop.clicked.connect(self._stop)
        bar.addWidget(self.btn_stop)

        self.btn_fwd5 = QPushButton(tr("player_fwd5"))
        self.btn_fwd5.clicked.connect(lambda: self._seek_rel(5000))
        bar.addWidget(self.btn_fwd5)

        self.lbl_speed = QLabel(tr("player_speed"))
        bar.addWidget(self.lbl_speed)
        self.rate_combo = QComboBox()
        for r in ("0.5x", "0.75x", "1.0x", "1.25x", "1.5x", "2.0x"):
            self.rate_combo.addItem(r, float(r[:-1]))
        self.rate_combo.setCurrentIndex(2)
        self.rate_combo.currentIndexChanged.connect(self._rate_changed)
        bar.addWidget(self.rate_combo)

        self.lbl_volume = QLabel(tr("player_volume"))
        bar.addWidget(self.lbl_volume)
        self.volume_slider = QSlider(Qt.Horizontal)
        self.volume_slider.setRange(0, 100)
        self.volume_slider.setValue(70)
        self.volume_slider.setFixedWidth(90)
        self.volume_slider.valueChanged.connect(self._volume_changed)
        bar.addWidget(self.volume_slider)
        self.btn_mute = QPushButton(tr("player_mute"))
        self.btn_mute.setCheckable(True)
        self.btn_mute.clicked.connect(self._toggle_mute)
        bar.addWidget(self.btn_mute)

        self.btn_summary = QPushButton(tr("player_summary"))
        self.btn_summary.setEnabled(False)
        self.btn_summary.clicked.connect(self._request_summary)
        bar.addWidget(self.btn_summary)
        bar.addStretch()
        root.addLayout(bar)

        bar2 = QHBoxLayout()
        self.btn_snap = QPushButton("Скриншот (PNG)")
        self.btn_snap.clicked.connect(self._take_snapshot)
        bar2.addWidget(self.btn_snap)

        self.btn_storyboard = QPushButton("Раскадровка 4×4")
        self.btn_storyboard.clicked.connect(self._make_storyboard)
        bar2.addWidget(self.btn_storyboard)

        self.btn_loop_a = QPushButton("Точка A")
        self.btn_loop_a.clicked.connect(self._set_loop_a)
        bar2.addWidget(self.btn_loop_a)

        self.btn_loop_b = QPushButton("Точка B")
        self.btn_loop_b.clicked.connect(self._set_loop_b)
        bar2.addWidget(self.btn_loop_b)

        self.btn_loop_clear = QPushButton("Сброс A-B")
        self.btn_loop_clear.setEnabled(False)
        self.btn_loop_clear.clicked.connect(self._clear_loop_ab)
        bar2.addWidget(self.btn_loop_clear)
        bar2.addStretch()
        root.addLayout(bar2)

        self.media_container = QWidget(self)
        self.media_stack = QVBoxLayout(self.media_container)
        self.media_stack.setContentsMargins(0, 0, 0, 0)
        self.media_stack.addWidget(self.video_widget)
        self.media_stack.addWidget(self.audio_screen)
        self.viewer_stack = QStackedWidget(self)
        self.viewer_stack.addWidget(self.media_container)
        viewer_page = QWidget(self)
        vlay = QVBoxLayout(viewer_page)
        vlay.setContentsMargins(0, 0, 0, 0)
        self.view_stack = QStackedWidget(viewer_page)
        self.image_label = QLabel()
        self.image_label.setAlignment(Qt.AlignCenter)
        self._image_pixmap = None
        self.view_stack.addWidget(self.image_label)
        self.text_view = QTextEdit()
        self.text_view.setReadOnly(True)
        self.text_view.setFont(QFont("Consolas"))
        self.view_stack.addWidget(self.text_view)
        archive_page = QWidget(self)
        alay = QVBoxLayout(archive_page)
        self.archive_list = QListWidget()
        alay.addWidget(self.archive_list, 1)
        hb_arch = QHBoxLayout()
        self.btn_extract = QPushButton("Распаковать архив в...")
        self.btn_extract.clicked.connect(self._extract_archive)
        hb_arch.addWidget(self.btn_extract)
        hb_arch.addStretch()
        alay.addLayout(hb_arch)
        self.view_stack.addWidget(archive_page)
        vlay.addWidget(self.view_stack, 1)
        self.viewer_stack.addWidget(viewer_page)
        root.addWidget(self.viewer_stack, 1)

        seek_bar = QHBoxLayout()
        self.seek_slider = QSlider(Qt.Horizontal)
        self.seek_slider.setRange(0, 0)
        self.seek_slider.sliderPressed.connect(self._seek_pressed)
        self.seek_slider.sliderReleased.connect(self._seek_released)
        self.seek_slider.sliderMoved.connect(self._seek_moved)
        seek_bar.addWidget(self.seek_slider, 1)
        self.time_label = QLabel("00:00 / 00:00")
        self.time_label.setFont(QFont("Consolas"))
        seek_bar.addWidget(self.time_label)
        root.addLayout(seek_bar)

        self.player.positionChanged.connect(self._on_position)
        self.player.durationChanged.connect(self._on_duration)
        self.player.playbackStateChanged.connect(self._on_state)
        self.player.errorOccurred.connect(self._on_error)
        self._buffer_attached = self.visualizer.attach_audio_buffer(
            self.player)
        self._update_media_visibility(video=False)

    def _take_snapshot(self):
        if not self._current_file or not self._is_video:
            QMessageBox.information(
                self, "Скриншот", "Откройте видеофайл для снимка кадра.")
            return
        ffmpeg_dir = find_ffmpeg_dir()
        if not ffmpeg_dir:
            QMessageBox.warning(self, "Скриншот", "ffmpeg не найден.")
            return
        out_dir = os.path.dirname(self._current_file)
        stem = os.path.splitext(os.path.basename(self._current_file))[0]
        pos_sec = max(0.0, self.player.position() / 1000.0)
        dst = unique_output_path(out_dir, f"{stem}_frame_{int(pos_sec)}s", ".png")
        exe = ffmpeg_exe_path(ffmpeg_dir)
        cmd = [exe, "-y", "-ss", f"{pos_sec:.3f}", "-i", self._current_file,
               "-frames:v", "1", "-q:v", "2", dst]
        flags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
        try:
            subprocess.run(cmd, check=True, capture_output=True, creationflags=flags)
            if os.path.isfile(dst):
                QMessageBox.information(
                    self, "Скриншот сохранён", f"Кадр в полном качестве сохранён:\n{dst}")
            else:
                raise RuntimeError("Файл кадра не создан")
        except Exception as e:
            QMessageBox.warning(self, "Ошибка скриншота", str(e))

    def _make_storyboard(self):
        if not self._current_file or not self._is_video:
            QMessageBox.information(
                self, "Раскадровка", "Откройте видеофайл в плеере.")
            return
        ffmpeg_dir = find_ffmpeg_dir()
        if not ffmpeg_dir:
            QMessageBox.warning(self, "Раскадровка", "ffmpeg не найден.")
            return
        try:
            dst = generate_contact_sheet(self._current_file, ffmpeg_dir)
            QMessageBox.information(
                self, "Раскадровка готова",
                f"Контакт-лист 4×4 сохранён:\n{dst}")
        except Exception as e:
            QMessageBox.warning(self, "Ошибка", str(e))

    def _set_loop_a(self):
        self._loop_a_ms = self.player.position()
        self.btn_loop_a.setText(
            f"A: {_format_duration(self._loop_a_ms / 1000)}")
        self.btn_loop_clear.setEnabled(True)

    def _set_loop_b(self):
        pos = self.player.position()
        if self._loop_a_ms is None or pos <= self._loop_a_ms:
            QMessageBox.warning(
                self, "Повтор A-B", "Точка B должна быть позже точки A.")
            return
        self._loop_b_ms = pos
        self.btn_loop_b.setText(
            f"B: {_format_duration(self._loop_b_ms / 1000)}")
        self.btn_loop_clear.setEnabled(True)
        self.player.setPosition(self._loop_a_ms)

    def _clear_loop_ab(self):
        self._loop_a_ms = None
        self._loop_b_ms = None
        self.btn_loop_a.setText("Точка A")
        self.btn_loop_b.setText("Точка B")
        self.btn_loop_clear.setEnabled(False)

    def retranslate(self):
        self.btn_open.setText(tr("player_open"))
        self.btn_back5.setText(tr("player_back5"))
        self.btn_fwd5.setText(tr("player_fwd5"))
        self.btn_stop.setText(tr("player_stop"))
        self.lbl_speed.setText(tr("player_speed"))
        self.lbl_volume.setText(tr("player_volume"))
        self.btn_summary.setText(tr("player_summary"))
        playing = self.player.playbackState() == QMediaPlayer.PlayingState
        self.btn_play.setText(tr("player_pause") if playing
                              else tr("player_play"))
        muted = self.btn_mute.isChecked()
        self.btn_mute.setText(tr("player_unmute") if muted
                              else tr("player_mute"))
        if not self._current_file:
            self.track_title.setText(tr("player_no_file"))
            self.track_meta.setText(tr("player_drop_hint"))

    def set_accent_color(self, color):
        self._accent_color = color
        self.visualizer.set_accent_color(color)

    def set_parent_hint(self, win):
        self._parent_hint = win

    def current_file(self):
        return self._current_file

    def load_and_play(self, path):
        self._load(path, autoplay=True)

    def stop_and_release(self):
        try:
            self.player.stop()
            self.player.setSource(QUrl())
            self.visualizer.stop()
        except Exception:
            pass

    def _is_media(self, ext):
        return ext in VIDEO_EXTENSIONS or ext in AUDIO_EXTENSIONS

    def _is_viewable(self, ext):
        return (self._is_media(ext) or ext in IMAGE_EXTENSIONS
                or ext in TEXT_EXTENSIONS or ext in ARCHIVE_EXTENSIONS)

    def _open_file_dialog(self):
        path, _ = QFileDialog.getOpenFileName(
            self, tr("player_open"), "", VIEWER_ALL_FILTER)
        if path:
            self._load(path, autoplay=True)

    def _load(self, path, autoplay=False):
        if not os.path.isfile(path):
            QMessageBox.warning(self, "Файл не найден", path)
            return
        self._clear_loop_ab()
        ext = os.path.splitext(path)[1].lower()
        if self._is_media(ext):
            self._current_file = path
            self._is_video = ext in VIDEO_EXTENSIONS
            self.viewer_stack.setCurrentIndex(0)
            self.player.setSource(QUrl.fromLocalFile(path))
            self._update_media_visibility(video=self._is_video)
            self.btn_summary.setEnabled(True)
            if self._is_video:
                self.track_title.setText("")
                self.track_meta.setText("")
            else:
                self.track_title.setText(os.path.basename(path))
                self.track_meta.setText(
                    f"{ext.upper()[1:]} • "
                    f"{_format_size(os.path.getsize(path))}")
                self.visualizer.set_volume(self.volume_slider.value())
            if autoplay:
                self.player.play()
            return
        if ext in IMAGE_EXTENSIONS:
            self._show_image(path)
        elif ext in TEXT_EXTENSIONS:
            self._show_text(path)
        elif ext in ARCHIVE_EXTENSIONS:
            self._show_archive(path)
        else:
            QMessageBox.warning(
                self, "Неподдерживаемый формат",
                f"Файл {os.path.basename(path)} не поддерживается.")

    def _show_image(self, path):
        self._image_pixmap = QPixmap(path)
        if self._image_pixmap.isNull():
            QMessageBox.warning(self, "Изображение",
                                f"Не удалось открыть:\n{path}")
            return
        self.player.setSource(QUrl())
        self.visualizer.set_playing(False)
        self.btn_summary.setEnabled(False)
        self.track_title.setText(os.path.basename(path))
        self.track_meta.setText(
            f"{os.path.splitext(path)[1].upper()[1:]} • "
            f"{_format_size(os.path.getsize(path))}")
        self.viewer_stack.setCurrentIndex(1)
        self.view_stack.setCurrentIndex(0)
        self._current_file = path
        self._scale_image()

    def _scale_image(self):
        if self._image_pixmap is None:
            return
        self.image_label.setPixmap(self._image_pixmap.scaled(
            self.image_label.size(), Qt.KeepAspectRatio,
            Qt.SmoothTransformation))

    def _on_tab_changed(self, idx):
        if idx == 5 and HAS_WEBENGINE and not getattr(self, "_browser_loaded", True):
            self._browser_loaded = True
            _ensure_webengine()
            if QWebEngineView is not None and self.browser_view is None:
                self.browser_profile = QWebEngineProfile("UniversalDownloaderProfile", self)
                self.browser_profile.downloadRequested.connect(self._browser_download_requested)
                self.browser_page = QWebEnginePage(self.browser_profile, self)
                self.browser_view = QWebEngineView(self)
                self.browser_view.setPage(self.browser_page)
                self.browser_view.urlChanged.connect(self._browser_url_changed)
                self.browser_view.loadFinished.connect(self._browser_load_finished)
                self._br_layout.addWidget(self.browser_view, 1)
            if self.browser_view is not None:
                self.browser_view.setUrl(QUrl(BROWSER_HOME_URL))
        if getattr(self, "overlay", None) is not None:
            self.overlay.clear_settled()
            self.overlay._scan_colliders()
            self.overlay.raise_()

    def resizeEvent(self, event):
        super().resizeEvent(event)
        self._scale_image()

    def _show_text(self, path):
        try:
            with open(path, "rb") as f:
                raw = f.read(2 * 1024 * 1024 + 1)
        except OSError as e:
            QMessageBox.warning(self, "Текстовый файл",
                                f"Не удалось открыть:\n{e}")
            return
        truncated = len(raw) > 2 * 1024 * 1024
        data = raw[:2 * 1024 * 1024]
        try:
            text = data.decode("utf-8")
        except UnicodeDecodeError:
            text = data.decode("cp1251", errors="replace")
        if truncated:
            text += "\n\n… (показаны первые 2 МБ файла)"
        self.player.setSource(QUrl())
        self.visualizer.set_playing(False)
        self.btn_summary.setEnabled(False)
        self.text_view.setPlainText(text)
        self.track_title.setText(os.path.basename(path))
        self.track_meta.setText(
            f"{os.path.splitext(path)[1].upper()[1:]} • "
            f"{_format_size(os.path.getsize(path))}")
        self.viewer_stack.setCurrentIndex(1)
        self.view_stack.setCurrentIndex(1)
        self._current_file = path

    def _show_archive(self, path):
        names, error = [], ""
        try:
            low = path.lower()
            if low.endswith(".zip"):
                with zipfile.ZipFile(path) as zf:
                    names = [f"{i.filename}  ({_format_size(i.file_size)})"
                             for i in zf.infolist() if not i.is_dir()]
            elif low.endswith((".tar", ".tar.gz", ".tgz", ".tar.bz2")):
                with tarfile.open(path, "r:*") as tf:
                    names = [f"{m.name}  ({_format_size(m.size)})"
                             for m in tf.getmembers() if m.isfile()]
            elif low.endswith(".gz"):
                with gzip.open(path, "rb") as srcf:
                    first = srcf.read(4096)
                names = [os.path.basename(path)[:-3] +
                         f"  (начало: {first[:40]!r})"]
        except Exception as e:
            error = str(e)
        if error:
            QMessageBox.warning(self, "Архив",
                                f"Не удалось открыть архив:\n{error}")
            return
        self.archive_list.clear()
        for name in names:
            self.archive_list.addItem(QListWidgetItem(name))
        if not names:
            self.archive_list.addItem(QListWidgetItem("(архив пуст)"))
        self.player.setSource(QUrl())
        self.visualizer.set_playing(False)
        self.btn_summary.setEnabled(False)
        self.track_title.setText(os.path.basename(path))
        self.track_meta.setText(
            f"{os.path.splitext(path)[1].upper()[1:]} • "
            f"{_format_size(os.path.getsize(path))} • файлов: {len(names)}")
        self.viewer_stack.setCurrentIndex(1)
        self.view_stack.setCurrentIndex(2)
        self._current_file = path

    def _extract_archive(self):
        path = self._current_file
        if not path or not os.path.isfile(path):
            QMessageBox.warning(self, "Архив", "Архив не выбран.")
            return
        dst = QFileDialog.getExistingDirectory(
            self, "Распаковать архив в...", get_data_dir())
        if not dst:
            return
        low = path.lower()
        try:
            if low.endswith(".zip"):
                with zipfile.ZipFile(path) as zf:
                    for info in zf.infolist():
                        if info.is_dir():
                            continue
                        name = info.filename.replace("\\", "/")
                        if name.startswith("/") or ".." in name.split("/"):
                            continue
                        zf.extract(info, dst)
            elif low.endswith((".tar", ".tar.gz", ".tgz", ".tar.bz2")):
                with tarfile.open(path, "r:*") as tf:
                    for member in tf.getmembers():
                        if not member.isfile():
                            continue
                        if member.name.startswith("/") or \
                                ".." in member.name.split("/"):
                            continue
                        tf.extract(member, dst)
            elif low.endswith(".gz"):
                out = os.path.join(dst, os.path.basename(path)[:-3])
                with gzip.open(path, "rb") as srcf, open(out, "wb") as out_f:
                    shutil.copyfileobj(srcf, out_f)
            else:
                raise RuntimeError("Неизвестный формат архива")
            QMessageBox.information(self, "Архив", f"Распаковано в:\n{dst}")
        except Exception as e:
            QMessageBox.critical(self, "Ошибка распаковки", str(e))

    def _update_media_visibility(self, video):
        self.video_widget.setVisible(bool(video))
        self.audio_screen.setVisible(not video)

    def _toggle_play(self):
        if not self._current_file:
            self._open_file_dialog()
            return
        if self.player.playbackState() == QMediaPlayer.PlayingState:
            self.player.pause()
        else:
            self.player.play()

    def _stop(self):
        self.player.stop()
        self.visualizer.stop()
        self.visualizer.set_playing(False)
        self._on_position(0)

    def _seek_rel(self, delta_ms):
        if self._duration_ms <= 0:
            return
        new_pos = max(0, min(self._duration_ms,
                             self.player.position() + delta_ms))
        self.player.setPosition(new_pos)

    def _seek_pressed(self):
        self._suppress_slider = True

    def _seek_released(self):
        self._suppress_slider = False
        if self._duration_ms > 0:
            self.player.setPosition(self.seek_slider.value())

    def _seek_moved(self, value):
        if self._duration_ms > 0 and not self._suppress_slider:
            self.player.setPosition(value)

    def _rate_changed(self):
        rate = self.rate_combo.currentData()
        try:
            self.player.setPlaybackRate(float(rate))
        except Exception:
            pass

    def _volume_changed(self, value):
        self.audio_output.setVolume(value / 100.0)
        self.visualizer.set_volume(value)
        if value > 0 and self.btn_mute.isChecked():
            self.btn_mute.setChecked(False)
            self.audio_output.setMuted(False)
            self.btn_mute.setText(tr("player_mute"))

    def _toggle_mute(self):
        muted = self.btn_mute.isChecked()
        self.audio_output.setMuted(muted)
        self.btn_mute.setText(tr("player_unmute") if muted
                              else tr("player_mute"))

    def _on_position(self, pos):
        if self._loop_a_ms is not None and self._loop_b_ms is not None:
            if pos >= self._loop_b_ms:
                self.player.setPosition(self._loop_a_ms)
                return
        if not self._suppress_slider:
            self.seek_slider.blockSignals(True)
            self.seek_slider.setValue(pos)
            self.seek_slider.blockSignals(False)
        self.time_label.setText(
            f"{_format_duration(pos / 1000)} / "
            f"{_format_duration(self._duration_ms / 1000)}")

    def _on_duration(self, dur):
        self._duration_ms = max(0, dur)
        self.seek_slider.setRange(0, self._duration_ms)
        self.time_label.setText(
            f"00:00 / {_format_duration(self._duration_ms / 1000)}")

    def _on_state(self, state):
        playing = state == QMediaPlayer.PlayingState
        self.btn_play.setText(tr("player_pause") if playing
                              else tr("player_play"))
        self.visualizer.set_playing(playing)

    def _on_error(self, error, error_string=""):
        msg = error_string or "Не удалось воспроизвести файл."
        box = QMessageBox(self)
        box.setWindowTitle("Ошибка воспроизведения")
        box.setText(msg)
        open_ext = box.addButton("Открыть системным плеером",
                                 QMessageBox.AcceptRole)
        to_conv = box.addButton("Отправить в конвертер",
                                QMessageBox.ActionRole)
        box.addButton("OK", QMessageBox.RejectRole)
        box.exec()
        clicked = box.clickedButton()
        if clicked == open_ext and self._current_file:
            QDesktopServices.openUrl(QUrl.fromLocalFile(self._current_file))
        elif clicked == to_conv and self._current_file:
            win = self._parent_hint
            if win is not None and hasattr(win, "conv_list"):
                if win.conv_list.add_media_path(self._current_file):
                    win.tabs.setCurrentIndex(2)
                    win._conv_update_formats()

    def _request_summary(self):
        if not self._current_file:
            return
        self.summaryRequested.emit(self._current_file)
        win = self._parent_hint
        if win is not None and hasattr(win, "_start_summary"):
            try:
                win._start_summary(url="", local_path=self._current_file)
            except Exception:
                pass

    def dragEnterEvent(self, event):
        if event.mimeData().hasUrls():
            for u in event.mimeData().urls():
                if u.isLocalFile():
                    ext = os.path.splitext(u.toLocalFile())[1].lower()
                    if self._is_viewable(ext):
                        event.acceptProposedAction()
                        return
        super().dragEnterEvent(event)

    def dragMoveEvent(self, event):
        if event.mimeData().hasUrls():
            event.acceptProposedAction()
        else:
            super().dragMoveEvent(event)

    def dropEvent(self, event):
        if not event.mimeData().hasUrls():
            super().dropEvent(event)
            return
        for u in event.mimeData().urls():
            if not u.isLocalFile():
                continue
            path = u.toLocalFile()
            ext = os.path.splitext(path)[1].lower()
            if self._is_viewable(ext):
                self._load(path, autoplay=self._is_media(ext))
                event.acceptProposedAction()
                return
        super().dropEvent(event)

    def _enter_fullscreen(self):
        if self._fullscreen or not self._is_video:
            return
        self._fullscreen = True
        self.video_widget.setWindowFlag(Qt.Window, True)
        self.video_widget.setWindowTitle("Видео — Esc для выхода")
        self.video_widget.setWindowState(Qt.WindowFullScreen)
        self.video_widget.show()
        self.video_widget.installEventFilter(self)

    def _exit_fullscreen(self):
        if not self._fullscreen:
            return
        self._fullscreen = False
        self.video_widget.removeEventFilter(self)
        self.video_widget.setWindowFlag(Qt.Window, False)
        self.video_widget.setWindowState(Qt.WindowNoState)
        self.media_stack.insertWidget(0, self.video_widget)
        self.video_widget.show()

    def eventFilter(self, obj, event):
        if obj is self.video_widget and self._fullscreen:
            if event.type() == QEvent.KeyPress and \
                    event.key() == Qt.Key_Escape:
                self._exit_fullscreen()
                return True
            if event.type() == QEvent.MouseButtonDblClick:
                self._exit_fullscreen()
                return True
        return super().eventFilter(obj, event)

    def mouseDoubleClickEvent(self, event: QMouseEvent):
        if event.button() == Qt.LeftButton and self._is_video and \
                self.video_widget.isVisible():
            self._enter_fullscreen()
            return
        super().mouseDoubleClickEvent(event)


# ----------------------------------------------------------------------------
# MediaListWidget и диалоговые окна (Качество, История, Парсер, Сеть, ИИ)
# ----------------------------------------------------------------------------

class MediaListWidget(QListWidget):
    filesChanged = Signal()

    def dragEnterEvent(self, event):
        if event.mimeData().hasUrls():
            event.acceptProposedAction()
        else:
            super().dragEnterEvent(event)

    def dragMoveEvent(self, event):
        if event.mimeData().hasUrls():
            event.acceptProposedAction()
        else:
            super().dragMoveEvent(event)

    def dropEvent(self, event):
        if not event.mimeData().hasUrls():
            super().dropEvent(event)
            return
        added = 0
        for url in event.mimeData().urls():
            if not url.isLocalFile():
                continue
            path = url.toLocalFile()
            if not os.path.isfile(path):
                continue
            if self.add_media_path(path):
                added += 1
        if added:
            self.filesChanged.emit()
            event.acceptProposedAction()
        else:
            super().dropEvent(event)

    def add_media_path(self, path):
        if classify_file(os.path.basename(path)) is None:
            return False
        for i in range(self.count()):
            if self.item(i).data(Qt.UserRole) == path:
                return False
        item = QListWidgetItem(os.path.basename(path))
        item.setData(Qt.UserRole, path)
        item.setToolTip(path)
        self.addItem(item)
        return True

    def remove_selected(self):
        for item in self.selectedItems():
            self.takeItem(self.row(item))

    def all_paths(self):
        return [self.item(i).data(Qt.UserRole) for i in range(self.count())]


class QualityDialog(QDialog):
    def __init__(self, parent, presets, default_index=0, info=None):
        super().__init__(parent)
        self.setWindowTitle(tr("quality_title"))
        self.setModal(True)
        self.result_index = -1
        layout = QVBoxLayout(self)
        head = QLabel(tr("quality_head"))
        head.setStyleSheet("font-weight: bold; font-size: 12pt;")
        layout.addWidget(head)
        if info is not None:
            title = (info.get("title") or "").strip()
            dur = info.get("duration")
            meta_lines = []
            if title:
                meta_lines.append(title)
            dur_str = _format_duration(dur)
            if dur_str:
                meta_lines.append(f"Длительность: {dur_str}")
            if meta_lines:
                meta = QLabel("\n".join(meta_lines))
                meta.setWordWrap(True)
                meta.setStyleSheet("color: #888888; font-size: 9pt;")
                layout.addWidget(meta)
        audio_index = next(
            (i for i, p in enumerate(presets)
             if p.get("kind", "").startswith("audio")), None)
        thumb_index = next(
            (i for i, p in enumerate(presets)
             if p.get("kind") == "thumbnail"), None)
        self._radios = []
        for i, preset in enumerate(presets):
            if i == audio_index:
                sep = QLabel("─── Аудио ───")
                sep.setStyleSheet("color: #888888; font-weight: bold;")
                sep.setAlignment(Qt.AlignCenter)
                layout.addWidget(sep)
            elif i == thumb_index:
                sep = QLabel("─── Дополнительно ───")
                sep.setStyleSheet("color: #888888; font-weight: bold;")
                sep.setAlignment(Qt.AlignCenter)
                layout.addWidget(sep)
            rb = QRadioButton(preset["label"])
            rb.setChecked(i == default_index)
            rb.clicked.connect(lambda _=False, idx=i: self._pick(idx))
            layout.addWidget(rb)
            self._radios.append(rb)
        buttons = QDialogButtonBox(
            QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
        buttons.button(QDialogButtonBox.Ok).setText(tr("quality_download"))
        buttons.button(QDialogButtonBox.Cancel).setText(tr("quality_cancel"))
        buttons.accepted.connect(self._accept)
        buttons.rejected.connect(self.reject)
        layout.addWidget(buttons)
        self.resize(500, 160 + 28 * len(presets))

    def _pick(self, idx):
        self.result_index = idx

    def _current(self):
        for i, rb in enumerate(self._radios):
            if rb.isChecked():
                return i
        return 0

    def _accept(self):
        self.result_index = self.result_index if self.result_index >= 0 \
            else self._current()
        self.accept()

    def exec_return(self):
        self.exec()
        return self.result_index


class ChoiceDialog(QDialog):
    def __init__(self, parent, title, message, options, show_apply_all=True):
        super().__init__(parent)
        self.setWindowTitle(title)
        self.setModal(True)
        self.result_value = options[0][0] if options else None
        self.apply_to_all = False
        layout = QVBoxLayout(self)
        msg = QLabel(message)
        msg.setWordWrap(True)
        layout.addWidget(msg)
        for i, (value, text) in enumerate(options):
            rb = QRadioButton(text)
            if i == 0:
                rb.setChecked(True)
            rb.clicked.connect(lambda _=False, v=value: self._pick(v))
            layout.addWidget(rb)

        self.chk_apply_all = None
        if show_apply_all:
            self.chk_apply_all = QCheckBox(
                "Применить ко всем файлам в текущей очереди")
            self.chk_apply_all.toggled.connect(
                lambda checked: setattr(self, "apply_to_all", bool(checked)))
            layout.addWidget(self.chk_apply_all)

        buttons = QDialogButtonBox(
            QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
        buttons.button(QDialogButtonBox.Ok).setText(tr("choice_continue"))
        buttons.button(QDialogButtonBox.Cancel).setText(tr("quality_cancel"))
        buttons.accepted.connect(self.accept)
        buttons.rejected.connect(self.reject)
        layout.addWidget(buttons)
        self.resize(480, 190 + 26 * len(options))

    def _pick(self, value):
        self.result_value = value
    def exec_return(self):
        if self.exec() != QDialog.Accepted:
            return None, False
        return self.result_value, self.apply_to_all


class LanguageDialog(QDialog):
    def __init__(self, parent=None, current="ru"):
        super().__init__(parent)
        self.setWindowTitle(tr("lang_dialog_title"))
        self.setModal(True)
        self.resize(420, 320)
        self.selected = current
        layout = QVBoxLayout(self)
        title = QLabel(tr("lang_dialog_title"))
        title.setStyleSheet("font-weight: bold; font-size: 12pt;")
        layout.addWidget(title)
        hint = QLabel(tr("lang_dialog_text"))
        hint.setWordWrap(True)
        layout.addWidget(hint)
        self._radios = []
        for code in ("ru", "en", "de", "fr", "ja", "zh", "es"):
            rb = QRadioButton(f"{LANGUAGE_NAMES[code]}  ({code})")
            if code == current:
                rb.setChecked(True)
            rb.clicked.connect(lambda _=False, c=code: self._pick(c))
            layout.addWidget(rb)
            self._radios.append(rb)
        buttons = QDialogButtonBox(QDialogButtonBox.Ok)
        buttons.button(QDialogButtonBox.Ok).setText(tr("lang_ok"))
        buttons.accepted.connect(self.accept)
        layout.addWidget(buttons)

    def _pick(self, code):
        self.selected = code

    def exec_return(self):
        self.exec()
        return self.selected


class HistoryDialog(QDialog):
    def __init__(self, parent, entries):
        super().__init__(parent)
        self.setWindowTitle(tr("history_title"))
        self.resize(660, 450)
        self._parent_window = parent
        layout = QVBoxLayout(self)
        layout.addWidget(QLabel(tr("history_hint")))

        self.search_hist = QLineEdit()
        self.search_hist.setPlaceholderText("Живой поиск по истории загрузок...")
        self.search_hist.textChanged.connect(self._filter_history)
        layout.addWidget(self.search_hist)

        self.listw = QListWidget(self)
        for entry in entries:
            text = (f"{entry.get('date', '')} — {entry.get('title', '?')}  "
                    f"[{entry.get('quality', '')}]")
            item = QListWidgetItem(text)
            item.setData(Qt.UserRole, entry)
            self.listw.addItem(item)
        self.listw.itemDoubleClicked.connect(self._open_folder)
        self.listw.currentItemChanged.connect(self._update_buttons)
        layout.addWidget(self.listw, 1)

        hb = QHBoxLayout()
        self.btn_open_folder = QPushButton(tr("history_open_folder"))
        self.btn_open_folder.clicked.connect(self._open_folder_selected)
        hb.addWidget(self.btn_open_folder)
        self.btn_open_player = QPushButton(tr("history_open_player"))
        self.btn_open_player.setEnabled(False)
        self.btn_open_player.clicked.connect(self._open_in_player)
        hb.addWidget(self.btn_open_player)
        self.btn_clear_hist = QPushButton("Очистить историю")
        self.btn_clear_hist.clicked.connect(self._clear_all_history)
        hb.addWidget(self.btn_clear_hist)
        hb.addStretch()
        layout.addLayout(hb)

        buttons = QDialogButtonBox(QDialogButtonBox.Close)
        buttons.rejected.connect(self.reject)
        buttons.clicked.connect(self.accept)
        layout.addWidget(buttons)
        if self.listw.count() > 0:
            self.listw.setCurrentRow(0)
        self._update_buttons()

    def _clear_all_history(self):
        self.listw.clear()
        self._update_buttons()
        parent = self._parent_window
        if parent is not None and hasattr(parent, "settings"):
            parent.settings.setValue("history", "[]")
            parent.settings.sync()

    def _filter_history(self, text):
        q = text.strip().lower()
        for i in range(self.listw.count()):
            it = self.listw.item(i)
            it.setHidden(bool(q) and q not in it.text().lower())

    def _selected_entry(self):
        item = self.listw.currentItem()
        return item.data(Qt.UserRole) if item is not None else None

    def _resolve_file_path(self, entry):
        if not entry:
            return ""
        folder = entry.get("path", "") or ""
        direct = entry.get("file", "") or ""
        if direct and os.path.isfile(direct):
            return direct
        if not folder or not os.path.isdir(folder):
            return ""
        title = (entry.get("title") or "").strip()
        if not title:
            return ""
        safe_stem = sanitize_filename(title)
        target_stem = safe_stem.lower()
        candidates = []
        for root_dir, _dirs, files in os.walk(folder):
            for name in files:
                stem, ext = os.path.splitext(name)
                if stem.lower() != target_stem:
                    continue
                if ext.lower() in VIDEO_EXTENSIONS or \
                        ext.lower() in AUDIO_EXTENSIONS:
                    candidates.append(os.path.join(root_dir, name))
        if not candidates:
            return ""
        candidates.sort(key=lambda p: os.path.getmtime(p), reverse=True)
        return candidates[0]

    def _update_buttons(self, *_args):
        entry = self._selected_entry()
        path = self._resolve_file_path(entry)
        can_play = bool(path) and (
            os.path.splitext(path)[1].lower() in VIDEO_EXTENSIONS or
            os.path.splitext(path)[1].lower() in AUDIO_EXTENSIONS)
        self.btn_open_player.setEnabled(can_play)

    def _open_folder_selected(self):
        item = self.listw.currentItem()
        if item is not None:
            self._open_folder(item)

    def _open_folder(self, item):
        entry = item.data(Qt.UserRole)
        folder = entry.get("path", "")
        file_path = self._resolve_file_path(entry)
        if file_path and os.path.isfile(file_path):
            if os.name == "nt":
                try:
                    subprocess.Popen(["explorer", "/select,",
                                      os.path.normpath(file_path)])
                    return
                except Exception:
                    pass
            folder = os.path.dirname(file_path)
        if folder and os.path.isdir(folder):
            QDesktopServices.openUrl(QUrl.fromLocalFile(folder))

    def _open_in_player(self):
        entry = self._selected_entry()
        path = self._resolve_file_path(entry)
        if not path or not os.path.isfile(path):
            QMessageBox.warning(
                self, "Файл не найден",
                "Не удалось найти файл на диске.")
            return
        parent = self._parent_window
        if parent is not None and hasattr(parent, "_open_in_player"):
            self.accept()
            parent._open_in_player(path)
        else:
            QDesktopServices.openUrl(QUrl.fromLocalFile(path))


class PageMediaParserThread(QThread):
    itemsReady = Signal(list)
    failed = Signal(str)

    def __init__(self, page_url, parent=None):
        super().__init__(parent)
        self.page_url = normalize_url(page_url)

    def run(self):
        try:
            req = urllib.request.Request(
                self.page_url,
                headers={"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)"})
            with urllib.request.urlopen(req, timeout=20) as resp:
                raw_html = resp.read().decode("utf-8", errors="replace")
            base_parts = urlsplit(self.page_url)
            base_origin = f"{base_parts.scheme}://{base_parts.netloc}"
            raw_links = re.findall(
                r'(?:src|href|data-src)\s*=\s*["\']([^"\']+)["\']',
                raw_html, flags=re.I)
            found, seen = [], set()
            for link in raw_links:
                link = html.unescape(link.strip())
                if not link or link.startswith(("data:", "javascript:", "#")):
                    continue
                if link.startswith("//"):
                    link = f"{base_parts.scheme}:{link}"
                elif link.startswith("/"):
                    link = base_origin + link
                elif not link.startswith("http"):
                    link = self.page_url.rsplit("/", 1)[0] + "/" + link
                path_low = urlsplit(link).path.lower()
                if path_low.endswith(DIRECT_FILE_EXTENSIONS):
                    if link not in seen:
                        seen.add(link)
                        name = unquote(os.path.basename(urlsplit(link).path)) or link
                        found.append({"url": link, "name": name})
            self.itemsReady.emit(found)
        except Exception as e:
            self.failed.emit(str(e))


class PageMediaParserDialog(QDialog):
    """Извлекает все картинки, аудио и видео с указанной веб-страницы."""

    def __init__(self, initial_url="", parent=None):
        super().__init__(parent)
        self.setWindowTitle("Парсер всех картинок и медиафайлов со страницы")
        self.resize(660, 480)
        self.selected_urls = []
        self._thread = None

        layout = QVBoxLayout(self)
        hb_top = QHBoxLayout()
        self.url_input = QLineEdit(initial_url)
        self.url_input.setPlaceholderText("Вставьте ссылку на статью, галерею или страницу...")
        hb_top.addWidget(self.url_input, 1)
        self.btn_scan = QPushButton("Найти файлы")
        self.btn_scan.clicked.connect(self._scan)
        hb_top.addWidget(self.btn_scan)
        layout.addLayout(hb_top)

        self.list_widget = QListWidget()
        layout.addWidget(self.list_widget, 1)

        hb_sel = QHBoxLayout()
        btn_all = QPushButton("Выбрать все")
        btn_all.clicked.connect(lambda: self._set_all_checked(True))
        hb_sel.addWidget(btn_all)
        btn_none = QPushButton("Снять выделение")
        btn_none.clicked.connect(lambda: self._set_all_checked(False))
        hb_sel.addWidget(btn_none)
        self.lbl_count = QLabel("Найдено файлов: 0")
        hb_sel.addWidget(self.lbl_count)
        hb_sel.addStretch()
        layout.addLayout(hb_sel)

        btns = QDialogButtonBox(QDialogButtonBox.Ok | QDialogButtonBox.Cancel)
        btns.button(QDialogButtonBox.Ok).setText("Добавить выбранные в очередь")
        btns.accepted.connect(self._accept_selected)
        btns.rejected.connect(self.reject)
        layout.addWidget(btns)

        if initial_url.strip():
            QTimer.singleShot(100, self._scan)

    def _scan(self):
        url = self.url_input.text().strip()
        if not url:
            return
        self.btn_scan.setEnabled(False)
        self.list_widget.clear()
        self.lbl_count.setText("Сканирую страницу...")
        self._thread = PageMediaParserThread(url, self)
        self._thread.itemsReady.connect(self._on_items)
        self._thread.failed.connect(
            lambda err: (self.btn_scan.setEnabled(True),
                         self.lbl_count.setText(f"Ошибка: {err}")))
        self._thread.finished.connect(self._thread.deleteLater)
        self._thread.start()

    def _on_items(self, items):
        self.btn_scan.setEnabled(True)
        self.list_widget.clear()
        for it in items:
            li = QListWidgetItem(f"{it['name']}  ({it['url'][:60]})")
            li.setData(Qt.UserRole, it["url"])
            li.setFlags(li.flags() | Qt.ItemIsUserCheckable)
            li.setCheckState(Qt.Checked)
            self.list_widget.addItem(li)
        self.lbl_count.setText(f"Найдено файлов: {len(items)}")

    def _set_all_checked(self, state):
        st = Qt.Checked if state else Qt.Unchecked
        for i in range(self.list_widget.count()):
            self.list_widget.item(i).setCheckState(st)

    def _accept_selected(self):
        self.selected_urls = []
        for i in range(self.list_widget.count()):
            it = self.list_widget.item(i)
            if it.checkState() == Qt.Checked:
                self.selected_urls.append(it.data(Qt.UserRole))
        self.accept()

    def closeEvent(self, event):
        try:
            if self._thread is not None and self._thread.isRunning():
                self._thread.itemsReady.disconnect()
                self._thread.failed.disconnect()
        except Exception:
            pass
        event.accept()


class NetworkSettingsDialog(QDialog):
    """Окно настройки прокси и подключения собственного туннеля по ссылке."""

    def __init__(self, settings, net_manager, parent=None):
        super().__init__(parent)
        self.settings = settings
        self.net_manager = net_manager
        self.setWindowTitle("Сеть: Прокси и подключение туннеля")
        self.resize(560, 360)

        layout = QVBoxLayout(self)
        mode = self.settings.value("net_mode", "direct")

        self.rb_direct = QRadioButton("Прямое подключение (без прокси и туннеля)")
        self.rb_proxy = QRadioButton("Обычный прокси (HTTP / SOCKS5)")
        self.rb_tunnel = QRadioButton("Туннель по ссылке (vless://, vmess://, trojan://)")

        if mode == "proxy":
            self.rb_proxy.setChecked(True)
        elif mode == "tunnel":
            self.rb_tunnel.setChecked(True)
        else:
            self.rb_direct.setChecked(True)

        layout.addWidget(self.rb_direct)
        layout.addWidget(self.rb_proxy)
        self.proxy_edit = QLineEdit(self.settings.value("net_proxy_url", ""))
        self.proxy_edit.setPlaceholderText("Например: socks5://127.0.0.1:1080 или http://user:pass@ip:port")
        layout.addWidget(self.proxy_edit)

        layout.addWidget(self.rb_tunnel)
        self.tunnel_edit = QLineEdit(self.settings.value("net_tunnel_uri", ""))
        self.tunnel_edit.setPlaceholderText("Вставьте ссылку vless://... или vmess://... или trojan://...")
        layout.addWidget(self.tunnel_edit)

        core = self.net_manager.find_core_binary()
        core_txt = (f"Ядро туннеля найдено: {os.path.basename(core)}"
                    if core else f"Для ссылок туннеля положите xray.exe в: {get_bin_dir()}")
        lbl_core = QLabel(core_txt)
        lbl_core.setStyleSheet("color: gray; font-size: 9pt;")
        lbl_core.setWordWrap(True)
        layout.addWidget(lbl_core)

        hb_test = QHBoxLayout()
        self.btn_apply = QPushButton("Применить и подключить")
        self.btn_apply.clicked.connect(self._apply_and_test)
        hb_test.addWidget(self.btn_apply)
        hb_test.addStretch()
        layout.addLayout(hb_test)

        self.lbl_status = QLabel("Текущий статус: " + (
            self.net_manager.active_proxy_url() or "Прямое соединение"))
        self.lbl_status.setWordWrap(True)
        layout.addWidget(self.lbl_status)

        btns = QDialogButtonBox(QDialogButtonBox.Close)
        btns.rejected.connect(self.accept)
        layout.addWidget(btns)

    def _apply_and_test(self):
        try:
            if self.rb_direct.isChecked():
                self.net_manager.stop_tunnel()
                self.settings.setValue("net_mode", "direct")
                self.lbl_status.setText("Режим: Прямое подключение.")
            elif self.rb_proxy.isChecked():
                purl = self.proxy_edit.text().strip()
                if not purl:
                    raise ValueError("Введите адрес прокси.")
                active = self.net_manager.start_manual_proxy(purl)
                self.settings.setValue("net_mode", "proxy")
                self.settings.setValue("net_proxy_url", purl)
                self.lbl_status.setText(f"Прокси подключён: {active}")
            else:
                uri = self.tunnel_edit.text().strip()
                if not uri:
                    raise ValueError("Вставьте ссылку конфигурации туннеля.")
                active = self.net_manager.start_tunnel_from_uri(uri)
                self.settings.setValue("net_mode", "tunnel")
                self.settings.setValue("net_tunnel_uri", uri)
                self.lbl_status.setText(f"Локальный туннель запущен: {active}")
            self.settings.sync()
        except Exception as e:
            self.lbl_status.setText(f"Ошибка: {e}")
            QMessageBox.warning(self, "Настройка сети", str(e))
# ----------------------------------------------------------------------------
# Менеджер локальных ИИ-моделей (Gemma 3/4, Qwen, DeepSeek, Whisper, HuggingFace)
# ----------------------------------------------------------------------------

class HFModelSearchThread(QThread):
    resultsReady = Signal(list)
    errorOccurred = Signal(str)

    def __init__(self, query, parent=None):
        super().__init__(parent)
        self.query = query.strip()

    def run(self):
        try:
            q = quote(self.query + " gguf")
            api_url = (f"https://huggingface.co/api/models?search={q}"
                       "&filter=gguf&sort=downloads&direction=-1&limit=15")
            req = urllib.request.Request(
                api_url, headers={"User-Agent": "UniversalDownloader/2.0"})
            with urllib.request.urlopen(req, timeout=20) as resp:
                repos = json.loads(resp.read().decode("utf-8", errors="replace"))
            found = []
            for repo in repos[:8]:
                repo_id = repo.get("id") or ""
                if not repo_id:
                    continue
                info_url = f"https://huggingface.co/api/models/{repo_id}"
                try:
                    r2 = urllib.request.Request(
                        info_url,
                        headers={"User-Agent": "UniversalDownloader/2.0"})
                    with urllib.request.urlopen(r2, timeout=15) as resp2:
                        details = json.loads(
                            resp2.read().decode("utf-8", errors="replace"))
                except Exception:
                    continue
                for sib in details.get("siblings") or []:
                    fname = sib.get("rfilename") or ""
                    if not fname.lower().endswith(".gguf"):
                        continue
                    if "mmproj" in fname.lower():
                        continue
                    size_bytes = (sib.get("lfs") or {}).get("size") or 0
                    found.append({
                        "repo": repo_id,
                        "filename": os.path.basename(fname),
                        "url": f"https://huggingface.co/{repo_id}/resolve/main/{fname}",
                        "size": size_bytes,
                    })
                    if len(found) >= 25:
                        break
                if len(found) >= 25:
                    break
            self.resultsReady.emit(found)
        except Exception as e:
            self.errorOccurred.emit(str(e))


class ModelDownloadThread(QThread):
    logLine = Signal(str)
    progressVal = Signal(float)
    done = Signal(bool, str)

    def __init__(self, url, dest_path, parent=None):
        super().__init__(parent)
        self.url = url
        self.dest_path = dest_path
        self._cancelled = False

    def cancel(self):
        self._cancelled = True

    def run(self):
        try:
            download_gguf_file(
                self.url, self.dest_path,
                log_cb=self.logLine.emit,
                progress_cb=self.progressVal.emit,
                cancelled_check=lambda: self._cancelled)
            self.done.emit(True, self.dest_path)
        except DownloadCancelledLocal:
            self.done.emit(False, "Загрузка модели отменена")
        except Exception as e:
            self.done.emit(False, str(e))


class AIModelManagerDialog(QDialog):
    """Окно выбора и загрузки локальных ИИ-моделей в папку ai_models."""

    def __init__(self, settings, parent=None):
        super().__init__(parent)
        self.settings = settings
        self.setWindowTitle("Локальные ИИ-модели (100% офлайн на ПК)")
        self.resize(740, 620)
        self._dl_thread = None
        self._search_thread = None

        layout = QVBoxLayout(self)

        active_path = self.settings.value("ai_model_path", "") or ""
        if not active_path or not os.path.isfile(active_path):
            active_path = os.path.join(get_ai_models_dir(), LLM_FILENAME)
        self.lbl_active = QLabel(
            f"Активная модель: {os.path.basename(active_path)}\n"
            f"Папка моделей: {get_ai_models_dir()}")
        self.lbl_active.setStyleSheet("font-weight: bold;")
        self.lbl_active.setWordWrap(True)
        layout.addWidget(self.lbl_active)

        gb_presets = QGroupBox(
            "1. Каталог рекомендованных локальных моделей (скачать в ai_models)")
        vb_p = QVBoxLayout(gb_presets)
        hb_p = QHBoxLayout()
        self.preset_combo = QComboBox()
        for item in LOCAL_AI_PRESETS:
            self.preset_combo.addItem(item["name"], item)
        hb_p.addWidget(self.preset_combo, 1)
        self.btn_dl_preset = QPushButton("Скачать и выбрать")
        self.btn_dl_preset.clicked.connect(self._download_preset)
        hb_p.addWidget(self.btn_dl_preset)
        vb_p.addLayout(hb_p)
        layout.addWidget(gb_presets)

        gb_hf = QGroupBox(
            "2. Бесплатный поиск моделей GGUF (Gemma 3/4, Qwen, DeepSeek) или свой файл")
        vb_hf = QVBoxLayout(gb_hf)
        hb_search = QHBoxLayout()
        self.hf_query = QLineEdit()
        self.hf_query.setPlaceholderText(
            "Например: gemma 3, gemma 4, deepseek r1, qwen 2.5...")
        self.hf_query.returnPressed.connect(self._search_hf)
        hb_search.addWidget(self.hf_query, 1)
        self.btn_hf_search = QPushButton("Найти GGUF")
        self.btn_hf_search.clicked.connect(self._search_hf)
        hb_search.addWidget(self.btn_hf_search)
        vb_hf.addLayout(hb_search)

        self.hf_list = QListWidget()
        self.hf_list.setMaximumHeight(110)
        vb_hf.addWidget(self.hf_list)

        hb_hf_act = QHBoxLayout()
        self.btn_dl_hf = QPushButton("Скачать выбранную из поиска")
        self.btn_dl_hf.clicked.connect(self._download_from_search)
        hb_hf_act.addWidget(self.btn_dl_hf)
        self.btn_pick_local = QPushButton("Выбрать свой .gguf файл с ПК...")
        self.btn_pick_local.clicked.connect(self._pick_local_gguf)
        hb_hf_act.addWidget(self.btn_pick_local)
        hb_hf_act.addStretch()
        vb_hf.addLayout(hb_hf_act)

        hb_url = QHBoxLayout()
        self.direct_url_edit = QLineEdit()
        self.direct_url_edit.setPlaceholderText(
            "Или вставьте прямую ссылку на .gguf файл...")
        hb_url.addWidget(self.direct_url_edit, 1)
        self.btn_dl_url = QPushButton("Скачать по ссылке")
        self.btn_dl_url.clicked.connect(self._download_direct_url)
        hb_url.addWidget(self.btn_dl_url)
        vb_hf.addLayout(hb_url)
        layout.addWidget(gb_hf)

        gb_saved = QGroupBox("3. Скачанные модели в папке ai_models")
        vb_s = QVBoxLayout(gb_saved)
        self.saved_list = QListWidget()
        self.saved_list.setMaximumHeight(95)
        vb_s.addWidget(self.saved_list)
        hb_s = QHBoxLayout()
        self.btn_use_saved = QPushButton("Сделать активной")
        self.btn_use_saved.clicked.connect(self._activate_saved)
        hb_s.addWidget(self.btn_use_saved)
        self.btn_del_saved = QPushButton("Удалить файл с диска")
        self.btn_del_saved.clicked.connect(self._delete_saved)
        hb_s.addWidget(self.btn_del_saved)
        hb_s.addStretch()
        vb_s.addLayout(hb_s)
        layout.addWidget(gb_saved)

        gb_hw = QGroupBox("4. Распознавание речи (Whisper) и мощность ПК")
        hb_hw = QHBoxLayout(gb_hw)
        hb_hw.addWidget(QLabel("Модель Whisper:"))
        self.whisper_combo = QComboBox()
        cur_w = self.settings.value("whisper_model", WHISPER_MODEL_SIZE)
        for code, label in WHISPER_MODELS_LIST:
            self.whisper_combo.addItem(label, code)
        idx_w = self.whisper_combo.findData(cur_w)
        if idx_w >= 0:
            self.whisper_combo.setCurrentIndex(idx_w)
        self.whisper_combo.currentIndexChanged.connect(self._save_hw_settings)
        hb_hw.addWidget(self.whisper_combo, 1)

        hb_hw.addWidget(QLabel("Контекст:"))
        self.ctx_combo = QComboBox()
        for ctx in (4096, 8192, 16384):
            self.ctx_combo.addItem(f"{ctx} токенов", ctx)
        cur_ctx = int(self.settings.value("ai_n_ctx", 8192))
        idx_c = self.ctx_combo.findData(cur_ctx)
        if idx_c >= 0:
            self.ctx_combo.setCurrentIndex(idx_c)
        self.ctx_combo.currentIndexChanged.connect(self._save_hw_settings)
        hb_hw.addWidget(self.ctx_combo)
        layout.addWidget(gb_hw)

        hb_prog = QHBoxLayout()
        self.dl_progress = QProgressBar()
        self.dl_progress.setRange(0, 100)
        self.dl_progress.setValue(0)
        self.dl_progress.setFormat("Готово")
        hb_prog.addWidget(self.dl_progress, 1)
        self.btn_cancel_dl = QPushButton("Отменить скачивание")
        self.btn_cancel_dl.setEnabled(False)
        self.btn_cancel_dl.clicked.connect(self._cancel_download)
        hb_prog.addWidget(self.btn_cancel_dl)
        layout.addLayout(hb_prog)

        self.lbl_status = QLabel("Все модели хранятся локально и работают без интернета.")
        self.lbl_status.setStyleSheet("color: gray;")
        layout.addWidget(self.lbl_status)

        btns = QDialogButtonBox(QDialogButtonBox.Close)
        btns.rejected.connect(self.accept)
        layout.addWidget(btns)

        self._refresh_saved_models()

    def _refresh_saved_models(self):
        self.saved_list.clear()
        folder = get_ai_models_dir()
        active = self.settings.value("ai_model_path", "") or ""
        for name in sorted(os.listdir(folder)):
            if not name.lower().endswith(".gguf"):
                continue
            full = os.path.join(folder, name)
            if not os.path.isfile(full):
                continue
            size_str = _format_size(os.path.getsize(full))
            mark = " [АКТИВНА]" if os.path.abspath(full) == os.path.abspath(active) else ""
            it = QListWidgetItem(f"{name} ({size_str}){mark}")
            it.setData(Qt.UserRole, full)
            self.saved_list.addItem(it)

    def _set_active_model(self, path):
        self.settings.setValue("ai_model_path", path)
        self.settings.sync()
        self.lbl_active.setText(
            f"Активная модель: {os.path.basename(path)}\n"
            f"Путь: {path}")
        self._refresh_saved_models()

    def _save_hw_settings(self):
        self.settings.setValue("whisper_model", self.whisper_combo.currentData())
        self.settings.setValue("ai_n_ctx", self.ctx_combo.currentData())
        self.settings.sync()

    def _start_model_download(self, url, filename):
        if self._dl_thread is not None and self._dl_thread.isRunning():
            return
        dest = os.path.join(get_ai_models_dir(), sanitize_filename(filename))
        if os.path.isfile(dest) and os.path.getsize(dest) > 50 * 1024 * 1024:
            self._set_active_model(dest)
            self.lbl_status.setText(f"Модель уже скачана и выбрана: {filename}")
            return
        self.btn_dl_preset.setEnabled(False)
        self.btn_dl_hf.setEnabled(False)
        self.btn_dl_url.setEnabled(False)
        self.btn_cancel_dl.setEnabled(True)
        self.dl_progress.setValue(0)
        self._dl_thread = ModelDownloadThread(url, dest, self)
        self._dl_thread.logLine.connect(self.lbl_status.setText)
        self._dl_thread.progressVal.connect(
            lambda v: (self.dl_progress.setValue(int(v)),
                       self.dl_progress.setFormat(f"{v:.1f}%")))
        self._dl_thread.done.connect(self._on_download_done)
        self._dl_thread.finished.connect(self._dl_thread.deleteLater)
        self._dl_thread.start()

    def _on_download_done(self, ok, info):
        self._dl_thread = None
        self.btn_dl_preset.setEnabled(True)
        self.btn_dl_hf.setEnabled(True)
        self.btn_dl_url.setEnabled(True)
        self.btn_cancel_dl.setEnabled(False)
        if ok:
            self._set_active_model(info)
            self.dl_progress.setFormat("Готово!")
            self.lbl_status.setText(f"Модель сохранена в ai_models: {os.path.basename(info)}")
        else:
            self.dl_progress.setValue(0)
            self.dl_progress.setFormat("Ошибка / Отмена")
            self.lbl_status.setText(info)

    def _cancel_download(self):
        if self._dl_thread is not None and self._dl_thread.isRunning():
            self._dl_thread.cancel()

    def _download_preset(self):
        data = self.preset_combo.currentData()
        if data:
            self._start_model_download(data["url"], data["filename"])

    def _search_hf(self):
        q = self.hf_query.text().strip()
        if not q:
            return
        self.btn_hf_search.setEnabled(False)
        self.hf_list.clear()
        self.lbl_status.setText(f"Ищу модели «{q}» на HuggingFace...")
        self._search_thread = HFModelSearchThread(q, self)
        self._search_thread.resultsReady.connect(self._on_hf_results)
        self._search_thread.errorOccurred.connect(
            lambda err: (self.btn_hf_search.setEnabled(True),
                         self.lbl_status.setText(f"Ошибка поиска: {err}")))
        self._search_thread.finished.connect(self._search_thread.deleteLater)
        self._search_thread.start()

    def _on_hf_results(self, items):
        self.btn_hf_search.setEnabled(True)
        self.hf_list.clear()
        for it in items:
            sz = _format_size(it.get("size")) or "размер неизвестен"
            li = QListWidgetItem(f"{it['filename']}  [{sz}]  — {it['repo']}")
            li.setData(Qt.UserRole, it)
            self.hf_list.addItem(li)
        self.lbl_status.setText(f"Найдено GGUF-файлов: {len(items)}")

    def _download_from_search(self):
        it = self.hf_list.currentItem()
        if it is None:
            return
        data = it.data(Qt.UserRole)
        self._start_model_download(data["url"], data["filename"])

    def _download_direct_url(self):
        url = self.direct_url_edit.text().strip()
        if not url:
            return
        fname = os.path.basename(urlsplit(url).path) or "custom_model.gguf"
        if not fname.lower().endswith(".gguf"):
            fname += ".gguf"
        self._start_model_download(url, fname)

    def _pick_local_gguf(self):
        path, _ = QFileDialog.getOpenFileName(
            self, "Выберите локальный файл модели GGUF",
            get_ai_models_dir(), "GGUF модели (*.gguf);;Все файлы (*)")
        if path and os.path.isfile(path):
            self._set_active_model(path)
            self.lbl_status.setText("Подключена локальная модель с диска.")

    def _activate_saved(self):
        it = self.saved_list.currentItem()
        if it is not None:
            self._set_active_model(it.data(Qt.UserRole))

    def _delete_saved(self):
        it = self.saved_list.currentItem()
        if it is None:
            return
        path = it.data(Qt.UserRole)
        ans = QMessageBox.question(
            self, "Удаление модели",
            f"Удалить файл модели с диска?\n{os.path.basename(path)}")
        if ans == QMessageBox.Yes:
            try:
                os.remove(path)
                self._refresh_saved_models()
                self.lbl_status.setText("Файл модели удалён.")
            except OSError as e:
                QMessageBox.warning(self, "Ошибка", str(e))

    def closeEvent(self, event):
        if self._dl_thread is not None and self._dl_thread.isRunning():
            self._dl_thread.cancel()
            self._dl_thread.wait(2000)
        event.accept()


# ----------------------------------------------------------------------------
# Поисковый поток и лента авторов
# ----------------------------------------------------------------------------

class SearchThread(QThread):
    resultReady = Signal(list)
    searchDone = Signal(bool, str)

    def __init__(self, query, source, browser="нет", cookies_file="",
                 parent=None):
        super().__init__(parent)
        self.query = query.strip()
        self.source = source
        self.browser = browser or "нет"
        self.cookies_file = cookies_file or ""

    def run(self):
        try:
            if self.source == "wikimedia":
                results = self._search_wikimedia()
            elif self.source == "rutube":
                results = self._search_rutube()
            elif self.source == "vkvideo":
                results = self._search_duckduckgo("site:vk.com")
            elif self.source == "okru":
                results = self._search_duckduckgo("site:ok.ru/video")
            else:
                results = self._search_ytdlp()
            self.resultReady.emit(results)
            if results:
                self.searchDone.emit(True, f"Найдено результатов: {len(results)}")
            else:
                self.searchDone.emit(True, "Ничего не найдено по запросу.")
        except Exception as e:
            self.searchDone.emit(False, f"Ошибка поиска: {e}")

    def _search_ytdlp(self, prefix=None):
        if prefix is None:
            prefix = ("scsearch40:" if self.source == "soundcloud"
                      else "ytsearch40:")
        results = []
        last_error = None
        for extract_flat in ("in_playlist", True):
            opts = {
                "quiet": True, "no_warnings": True,
                "skip_download": True, "extract_flat": extract_flat,
                "socket_timeout": 20,
            }
            apply_ytdlp_auth(opts, self.browser, self.cookies_file)
            try:
                with yt_dlp.YoutubeDL(opts) as ydl:
                    info = ydl.extract_info(prefix + self.query,
                                            download=False)
            except Exception as e:
                last_error = e
                continue
            for entry in info.get("entries") or []:
                if not entry:
                    continue
                url = (entry.get("url") or entry.get("webpage_url")
                       or entry.get("id") or "")
                if not url:
                    continue
                if not url.startswith("http"):
                    if self.source == "youtube":
                        url = f"https://youtube.com{url}"
                    elif self.source == "soundcloud":
                        url = url.lstrip("/")
                        if not url.startswith("soundcloud.com"):
                            url = f"https://soundcloud.com{url}"
                    else:
                        url = "https://" + url
                results.append({
                    "url": url,
                    "title": entry.get("title") or "Без названия",
                    "author": entry.get("uploader") or entry.get("channel")
                              or "",
                    "duration": entry.get("duration") or 0,
                    "kind": "video",
                })
            if results:
                return results
        if not results and last_error is not None:
            raise RuntimeError(f"Поиск через yt-dlp не удался: {last_error}")
        return results

    def _search_rutube(self):
        try:
            results = self._search_ytdlp(prefix="rutubesearch40:")
        except Exception:
            results = []
        if results:
            return results
        api_url = ("https://rutube.ru/api/search/video/?query=" + quote(self.query) + "&page=1")
        req = urllib.request.Request(api_url, headers={
            "User-Agent": "Mozilla/5.0", "Accept": "application/json"})
        with urllib.request.urlopen(req, timeout=30) as resp:
            data = json.loads(resp.read().decode("utf-8", errors="replace"))
        results = []
        for item in (data.get("results") or [])[:MAX_SEARCH_RESULTS]:
            if not isinstance(item, dict):
                continue
            url = item.get("video_url") or item.get("url") or ""
            if not url:
                continue
            author_obj = item.get("author")
            author = (author_obj.get("name", "")
                      if isinstance(author_obj, dict) else "")
            results.append({
                "url": url,
                "title": item.get("title") or "Без названия",
                "author": author,
                "duration": item.get("duration") or 0,
                "kind": "video",
            })
        return results

    def _search_duckduckgo(self, site_query):
        q = quote(site_query + " " + self.query)
        pages = ("https://duckduckgo.com" + q,
                 "https://duckduckgo.com" + q)
        headers = {"User-Agent": "Mozilla/5.0", "Accept": "text/html",
                   "Accept-Encoding": "identity"}
        results, seen = [], set()
        for page_url in pages:
            try:
                req = urllib.request.Request(page_url, headers=headers)
                with urllib.request.urlopen(req, timeout=30) as resp:
                    page = resp.read().decode("utf-8", errors="replace")
            except Exception:
                continue
            for m_url, title in re.findall(
                    r'<a[^>]+href="([^"]+)"[^>]*>(.*?)</a>', page):
                target = m_url
                if "uddg=" in target:
                    mm = re.search(r"uddg=([^&]+)", target)
                    if mm:
                        target = unquote(mm.group(1))
                if target.startswith("//"):
                    target = "https:" + target
                if not target.startswith("http"):
                    continue
                low = target.lower()
                if not ("vk.com" in low or "vkvideo.ru" in low
                        or "ok.ru/video" in low):
                    continue
                if target in seen:
                    continue
                seen.add(target)
                clean = html.unescape(re.sub(r"<[^>]+>", "", title)).strip()
                results.append({
                    "url": target,
                    "title": clean or "Без названия",
                    "author": "DuckDuckGo",
                    "duration": 0,
                    "kind": "video",
                })
                if len(results) >= MAX_SEARCH_RESULTS:
                    return results
        return results

    def _search_wikimedia(self):
        api_url = WIKIMEDIA_API_URL + quote(self.query)
        req = urllib.request.Request(
            api_url, headers={"User-Agent": WIKIMEDIA_USER_AGENT})
        with urllib.request.urlopen(req, timeout=30) as resp:
            data = json.loads(resp.read().decode("utf-8", errors="replace"))
        results = []
        query = data.get("query") if isinstance(data, dict) else None
        pages = (query or {}).get("pages") or {}
        if not isinstance(pages, dict):
            pages = {}
        for page in pages.values():
            if not isinstance(page, dict):
                continue
            infos = page.get("imageinfo") or []
            if not isinstance(infos, list) or not infos or \
                    not isinstance(infos[0], dict):
                continue
            info = infos[0]
            url = info.get("url") or ""
            low = url.lower()
            if not url or not low.endswith(SEARCH_IMAGE_EXTS):
                continue
            w = info.get("width") or 0
            h = info.get("height") or 0
            res_str = f"{w}×{h}" if w and h else ""
            results.append({
                "url": url,
                "title": page.get("title") or "Без названия",
                "author": info.get("user") or "Wikimedia Commons",
                "resolution": res_str,
                "kind": "file",
            })
            if len(results) >= MAX_SEARCH_RESULTS:
                break
        return results


class SearchResultListWidget(QListWidget):
    downloadRequested = Signal()

    def __init__(self, parent=None):
        super().__init__(parent)

    def selected_result(self):
        item = self.currentItem()
        if item is None:
            return None
        return item.data(Qt.UserRole)


class AuthorProbeThread(QThread):
    probeDone = Signal(str, str)

    def __init__(self, url, browser="нет", cookies_file="", parent=None):
        super().__init__(parent)
        self.url = url
        self.browser = browser or "нет"
        self.cookies_file = cookies_file or ""

    def run(self):
        title = author_host_label(self.url)
        try:
            opts = {"quiet": True, "no_warnings": True, "skip_download": True,
                    "extract_flat": True, "playlistend": 1,
                    "socket_timeout": 15}
            apply_ytdlp_auth(opts, self.browser, self.cookies_file)
            with yt_dlp.YoutubeDL(opts) as ydl:
                info = ydl.extract_info(self.url, download=False)
            title = info.get("channel") or info.get("uploader") or title
        except Exception:
            pass
        self.probeDone.emit(self.url, title)


class AuthorFeedThread(QThread):
    logLine = Signal(str, str)
    itemFound = Signal(dict)
    finishedAll = Signal(bool, str)

    def __init__(self, authors, target_url="", browser="нет",
                 cookies_file="", parent=None):
        super().__init__(parent)
        self.authors = list(authors or [])
        self.target_url = target_url or ""
        self.browser = browser or "нет"
        self.cookies_file = cookies_file or ""
        self._cancelled = False

    def cancel(self):
        self._cancelled = True

    def _check(self):
        if self._cancelled:
            raise DownloadCancelledLocal()

    def run(self):
        try:
            targets = []
            if self.target_url:
                targets = [{"url": self.target_url,
                            "title": author_host_label(self.target_url)}]
            else:
                targets = self.authors[:AUTHOR_FEED_MAX_AUTHORS]
            if not targets:
                self.finishedAll.emit(False,
                                      "Список авторов пуст — добавьте хотя бы одного.")
                return
            total_found = 0
            for i, author in enumerate(targets, 1):
                self._check()
                url = author.get("url", "")
                if not url:
                    continue
                label = author.get("title") or author_host_label(url)
                self.logLine.emit(f"Автор {i}/{len(targets)}: {label}", "DL")
                try:
                    found = self._fetch_author(url)
                except DownloadCancelledLocal:
                    raise
                except Exception as e:
                    self.logLine.emit(f"  не удалось получить ленту: {e}", "WARN")
                    continue
                for item in found:
                    self._check()
                    item["author_title"] = label
                    self.itemFound.emit(item)
                    total_found += 1
            if total_found == 0:
                self.finishedAll.emit(
                    False, "Не найдено ни одного ролика. Проверьте ссылки.")
            else:
                self.finishedAll.emit(True, f"Получено роликов: {total_found}")
        except DownloadCancelledLocal:
            self.finishedAll.emit(False, "Обновление ленты отменено")
        except Exception as e:
            self.finishedAll.emit(False, f"Ошибка: {e}")

    def _fetch_author(self, author_url):
        opts = {
            "quiet": True, "no_warnings": True,
            "skip_download": True,
            "extract_flat": True,
            "playlistend": AUTHOR_FEED_MAX_ITEMS,
            "socket_timeout": 20,
        }
        apply_ytdlp_auth(opts, self.browser, self.cookies_file)
        with yt_dlp.YoutubeDL(opts) as ydl:
            info = ydl.extract_info(author_url, download=False)
        entries = info.get("entries") or []
        results = []
        for entry in entries[:AUTHOR_FEED_MAX_ITEMS]:
            if not entry:
                continue
            url = entry.get("url") or entry.get("webpage_url") or ""
            if not url:
                vid = entry.get("id")
                if vid and "youtube" in author_url:
                    url = f"https://youtube.com{vid}"
            if not url:
                continue
            if not url.startswith("http"):
                if "youtube" in author_url:
                    url = f"https://youtube.com{url}"
                else:
                    url = "https://" + url
            results.append({
                "url": url,
                "title": entry.get("title") or "Без названия",
                "uploader": entry.get("uploader") or "",
                "duration": entry.get("duration") or 0,
                "timestamp": entry.get("timestamp") or 0,
            })
        return results


# ----------------------------------------------------------------------------
# ИИ-пересказ и Чат с видео (SummaryThread + SummaryDialog)
# ----------------------------------------------------------------------------

class SummaryThread(QThread):
    progressLine = Signal(str)
    progressVal = Signal(float)
    transcriptReady = Signal(str, str)
    summaryDone = Signal(bool, str)

    def __init__(self, url, browser, cookies_file,
                 local_path="", style="detailed", parent=None):
        super().__init__(parent)
        self.url = url
        self.local_path = local_path or ""
        self.browser = browser or "нет"
        self.cookies_file = cookies_file or ""
        self.style = style or "detailed"
        self._cancelled = False

        s = QSettings(ORG_NAME, "App")
        self.custom_model_path = s.value("ai_model_path", "") or ""
        self.whisper_size = s.value("whisper_model", WHISPER_MODEL_SIZE) or WHISPER_MODEL_SIZE
        self.n_ctx = int(s.value("ai_n_ctx", 8192))

    def cancel(self):
        self._cancelled = True

    def _check(self):
        if self._cancelled:
            raise DownloadCancelledLocal()

    def run(self):
        try:
            summary = self._run_inner()
            self.summaryDone.emit(True, summary)
        except DownloadCancelledLocal:
            self.summaryDone.emit(False, "Пересказ отменён")
        except Exception as e:
            self.summaryDone.emit(False, str(e))

    def _run_inner(self):
        ffmpeg_dir = find_ffmpeg_dir()
        if self.local_path:
            return self._run_local(ffmpeg_dir)
        return self._run_url(ffmpeg_dir)

    def _run_local(self, ffmpeg_dir):
        if ffmpeg_dir is None:
            ffmpeg_dir = download_ffmpeg(
                get_data_dir(),
                lambda msg, _tag="": self.progressLine.emit(msg))
        if not os.path.isfile(self.local_path):
            raise RuntimeError(f"Файл не найден: {self.local_path}")
        base = os.path.splitext(os.path.basename(self.local_path))[0]
        self.progressLine.emit(f"Файл: {base}")
        workdir = tempfile.mkdtemp(prefix="summary_local_")
        try:
            self.progressLine.emit("Конвертирую звук для распознавания...")
            wav = os.path.join(workdir, "audio.wav")
            convert_to_wav(self.local_path, ffmpeg_dir, wav)
            self._check()
            self.progressVal.emit(0.0)
            self.progressLine.emit(f"Распознаю речь локально (Whisper {self.whisper_size})...")
            text = transcribe_wav(
                wav, get_ai_models_dir(),
                lambda pct: self.progressVal.emit(pct),
                cancelled_check=self._check,
                whisper_size=self.whisper_size)
        finally:
            shutil.rmtree(workdir, ignore_errors=True)
        self._check()
        if not text or len(text.strip()) < 40:
            raise RuntimeError(
                "Речь в файле не распознана (нет слов или звук слишком тихий).")
        self.progressLine.emit(f"Распознано {len(text)} символов речи.")
        model_path = ensure_llm_model(
            get_ai_models_dir(), self.progressLine.emit,
            cancelled_check=self._check,
            custom_model_path=self.custom_model_path)
        self.transcriptReady.emit(text, model_path)
        summary = summarize_text(
            text, model_path, self.progressLine.emit,
            cancelled_check=self._check, n_ctx=self.n_ctx, style=self.style)
        self.progressVal.emit(100.0)
        return summary

    def _run_url(self, ffmpeg_dir):
        self.progressLine.emit("Получаю субтитры ролика...")
        title, text = None, None
        try:
            title, text = fetch_subtitles_text(
                self.url, self.cookies_file, self.browser)
            if title:
                self.progressLine.emit(f"Видео: {title}")
        except Exception as e:
            self.progressLine.emit(f"Субтитры недоступны ({e})")
        self._check()
        if text:
            self.progressLine.emit("Субтитры найдены — пересказываю по ним.")
        else:
            self.progressLine.emit(
                f"Субтитров нет — распознаю речь локально (Whisper {self.whisper_size})...")
            if ffmpeg_dir is None:
                ffmpeg_dir = download_ffmpeg(
                    get_data_dir(),
                    lambda msg, _tag="": self.progressLine.emit(msg))
            workdir = tempfile.mkdtemp(prefix="summary_")
            try:
                self.progressLine.emit("Скачиваю только аудиодорожку...")
                audio = download_audio_for_transcription(
                    self.url, self.cookies_file, self.browser, workdir,
                    ffmpeg_dir=ffmpeg_dir)
                self._check()
                self.progressLine.emit("Конвертирую звук для распознавания...")
                wav = os.path.join(workdir, "audio.wav")
                convert_to_wav(audio, ffmpeg_dir, wav)
                self._check()
                self.progressVal.emit(0.0)
                text = transcribe_wav(
                    wav, get_ai_models_dir(),
                    lambda pct: self.progressVal.emit(pct),
                    cancelled_check=self._check,
                    whisper_size=self.whisper_size)
                self.progressLine.emit(f"Распознано {len(text)} символов речи.")
            finally:
                shutil.rmtree(workdir, ignore_errors=True)
        self._check()
        model_path = ensure_llm_model(
            get_ai_models_dir(), self.progressLine.emit,
            cancelled_check=self._check,
            custom_model_path=self.custom_model_path)
        self.transcriptReady.emit(text, model_path)
        summary = summarize_text(
            text, model_path, self.progressLine.emit,
            cancelled_check=self._check, n_ctx=self.n_ctx, style=self.style)
        self.progressVal.emit(100.0)
        return summary


class VideoChatThread(QThread):
    answerReady = Signal(str)

    def __init__(self, transcript, question, model_path, n_ctx=8192, parent=None):
        super().__init__(parent)
        self.transcript = transcript
        self.question = question
        self.model_path = model_path
        self.n_ctx = n_ctx

    def run(self):
        try:
            ans = ask_about_transcript(
                self.transcript, self.question, self.model_path, self.n_ctx)
            self.answerReady.emit(ans)
        except Exception as e:
            self.answerReady.emit(f"Ошибка ответа ИИ: {e}")


class SummaryDialog(QDialog):
    def __init__(self, parent):
        super().__init__(parent)
        self.setWindowTitle(tr("summary_title"))
        self.resize(700, 600)
        self.summary_text = ""
        self._transcript = ""
        self._model_path = ""
        self._chat_thread = None
        self.dark = bool(parent.dark_theme) if parent is not None else False
        self.custom_text = getattr(parent, "custom_text", "") if parent else ""
        layout = QVBoxLayout(self)

        self.log_view = QTextEdit()
        self.log_view.setReadOnly(True)
        self.log_view.setFont(QFont("Consolas"))
        layout.addWidget(self.log_view, 1)

        self.progress = QProgressBar()
        self.progress.setRange(0, 100)
        self.progress.setValue(0)
        layout.addWidget(self.progress)

        # Чат с видео (вопросы по расшифровке)
        hb_chat = QHBoxLayout()
        self.chat_input = QLineEdit()
        self.chat_input.setPlaceholderText(
            "Задайте вопрос по содержанию видео (после завершения анализа)...")
        self.chat_input.setEnabled(False)
        self.chat_input.returnPressed.connect(self._ask_chat)
        hb_chat.addWidget(self.chat_input, 1)
        self.btn_ask = QPushButton("Спросить ИИ")
        self.btn_ask.setEnabled(False)
        self.btn_ask.clicked.connect(self._ask_chat)
        hb_chat.addWidget(self.btn_ask)
        layout.addLayout(hb_chat)

        hb = QHBoxLayout()
        self.btn_copy = QPushButton(tr("summary_copy"))
        self.btn_copy.setEnabled(False)
        self.btn_copy.clicked.connect(self._copy)
        hb.addWidget(self.btn_copy)

        self.btn_save = QPushButton("Сохранить в .txt / .md...")
        self.btn_save.setEnabled(False)
        self.btn_save.clicked.connect(self._save_to_file)
        hb.addWidget(self.btn_save)

        hb.addStretch()
        btn_close = QPushButton(tr("summary_close"))
        btn_close.clicked.connect(self.close)
        hb.addWidget(btn_close)
        layout.addLayout(hb)

    def set_transcript_context(self, text, model_path):
        self._transcript = text
        self._model_path = model_path

    def _ask_chat(self):
        q = self.chat_input.text().strip()
        if not q or not self._transcript or not self._model_path:
            return
        self.chat_input.clear()
        self.chat_input.setEnabled(False)
        self.btn_ask.setEnabled(False)
        self.log_view.append(f"\n<b>Вопрос:</b> {html.escape(q)}")
        s = QSettings(ORG_NAME, "App")
        n_ctx = int(s.value("ai_n_ctx", 8192))
        self._chat_thread = VideoChatThread(
            self._transcript, q, self._model_path, n_ctx, self)
        self._chat_thread.answerReady.connect(self._on_chat_answer)
        self._chat_thread.finished.connect(self._chat_thread.deleteLater)
        self._chat_thread.start()

    def _on_chat_answer(self, ans):
        self.chat_input.setEnabled(True)
        self.btn_ask.setEnabled(True)
        self.log_view.append(f"<b>Ответ ИИ:</b> {html.escape(ans)}\n")
        sb = self.log_view.verticalScrollBar()
        sb.setValue(sb.maximum())

    def _save_to_file(self):
        if not self.summary_text:
            return
        path, _ = QFileDialog.getSaveFileName(
            self, "Сохранить пересказ", "summary.md",
            "Markdown (*.md);;Текстовый файл (*.txt)")
        if path:
            with open(path, "w", encoding="utf-8") as f:
                f.write(self.summary_text)
            QMessageBox.information(self, "Сохранено", f"Файл сохранён:\n{path}")

    def _copy(self):
        if not self.summary_text:
            return
        QApplication.clipboard().setText(self.summary_text)
        self.btn_copy.setText(tr("summary_copied"))
        QTimer.singleShot(2000, self,
                          lambda: self.btn_copy.setText(tr("summary_copy")))

    def append_log(self, text):
        color = get_color_for_tag("DL", self.dark, self.custom_text or None)
        self.log_view.append(
            f'<span style="color: {color}">{html.escape(text)}</span>')
        sb = self.log_view.verticalScrollBar()
        sb.setValue(sb.maximum())

    def set_progress(self, pct):
        self.progress.setValue(int(pct))

    def set_summary(self, text):
        self.summary_text = text
        self.log_view.append("")
        self.log_view.append("───── ПЕРЕСКАЗ ─────")
        self.log_view.append(html.escape(text))
        self.log_view.append("──────────────────────")
        self.btn_copy.setEnabled(True)
        self.btn_save.setEnabled(True)
        if self._transcript and self._model_path:
            self.chat_input.setEnabled(True)
            self.btn_ask.setEnabled(True)

    def show_error(self, text):
        err_color = get_color_for_tag("ERROR", self.dark)
        self.log_view.append(
            f'<span style="color: {err_color}">ОШИБКА: '
            f'{html.escape(text)}</span>')

    def closeEvent(self, event):
        parent = self.parent()
        if parent is not None:
            if parent.summary_thread is not None:
                try:
                    parent.summary_thread.progressLine.disconnect()
                    parent.summary_thread.progressVal.disconnect()
                    parent.summary_thread.transcriptReady.disconnect()
                    parent.summary_thread.summaryDone.disconnect()
                except Exception:
                    pass
                parent.summary_thread.cancel()
            parent.summary_dialog = None
        self.deleteLater()
        event.accept()


# ----------------------------------------------------------------------------
# DownloadThread, UpdateCheckThread и ConvertThread
# ----------------------------------------------------------------------------

class DownloadThread(QThread):
    logLine = Signal(str, str)
    statusChanged = Signal(str, str)
    progressChanged = Signal(float, str)
    speedChanged = Signal(float)
    qualityRequested = Signal(list, int, object)
    choiceRequested = Signal(str, str, list)
    infoReady = Signal(str)
    uploaderReady = Signal(str)
    finished2 = Signal(str, str, bool)

    def __init__(self, url, was_video, browser, download_path,
                 last_quality_label, cookies_file="",
                 whole_playlist=False, conflict_mode="ask",
                 batch_conflict_action=None, queue_seen_stems=None,
                 reserved_titles=None, sponsorblock=False,
                 trim_start="", trim_end="",
                 filename_template="%(title)s.%(ext)s",
                 min_duration_min=0, max_duration_min=0,
                 days_limit=0, reject_words="",
                 rate_limit_str="", rate_limit_bytes=0,
                 parent=None):
        super().__init__(parent)
        self.url = url
        self.was_video = was_video
        self.browser = browser or "нет"
        self.cookies_file = cookies_file or ""
        self.download_path = download_path
        self.last_quality_label = last_quality_label
        self.whole_playlist = whole_playlist
        self.conflict_mode = conflict_mode or "ask"
        self.batch_conflict_action = batch_conflict_action
        self.queue_seen_stems = set(queue_seen_stems or [])
        self.reserved_titles = set(reserved_titles or [])
        self.sponsorblock = bool(sponsorblock)
        self.trim_start = (trim_start or "").strip()
        self.trim_end = (trim_end or "").strip()
        self.filename_template = filename_template or "%(title)s.%(ext)s"
        self.min_duration_min = int(min_duration_min or 0)
        self.max_duration_min = int(max_duration_min or 0)
        self.days_limit = int(days_limit or 0)
        self.reject_words = (reject_words or "").strip()
        self.rate_limit_str = (rate_limit_str or "").strip()
        self.rate_limit_bytes = int(rate_limit_bytes or 0)
        self.custom_title = ""
        self.app_dir = get_data_dir()
        self.ffmpeg_dir = None
        self._cancelled = False
        self._proc = None
        self._dialog_result = None
        self._dialog_event = threading.Event()
        self._expected_path = ""

    def _ask(self, signal, *args):
        self._dialog_result = None
        self._dialog_event.clear()
        signal.emit(*args)
        while not self._dialog_event.wait(0.2):
            if self._cancelled:
                return None
        return self._dialog_result

    def set_dialog_result(self, value):
        self._dialog_result = value
        self._dialog_event.set()

    def cancel(self):
        self._cancelled = True
        self._dialog_event.set()
        if self._proc is not None:
            try:
                self._proc.kill()
            except Exception:
                pass

    def _apply_cookies(self, opts):
        return apply_ytdlp_auth(opts, self.browser, self.cookies_file)

    def _cmd_cookies(self):
        res = []
        if self.cookies_file and os.path.isfile(self.cookies_file):
            res.extend(["--cookies", self.cookies_file])
        elif self.browser not in NO_COOKIE_VALUES:
            res.extend(["--cookies-from-browser", self.browser])
        s = QSettings(ORG_NAME, "App")
        mode = s.value("net_mode", "direct")
        if mode == "proxy":
            p = (s.value("net_proxy_url", "") or "").strip()
            if p:
                res.extend(["--proxy", p])
        elif mode == "tunnel":
            res.extend(["--proxy", f"socks5://127.0.0.1:{LOCAL_TUNNEL_PORT}"])
        return res

    def _ensure_ffmpeg(self):
        if self.ffmpeg_dir:
            return self.ffmpeg_dir
        found = find_ffmpeg_dir()
        if found:
            self.ffmpeg_dir = found
            return found
        self.ffmpeg_dir = download_ffmpeg(self.app_dir,
                                          lambda t, tag="":
                                          self.logLine.emit(t, tag))
        return self.ffmpeg_dir

    def _probe_info(self):
        opts = {"quiet": True, "no_warnings": True, "skip_download": True,
                "socket_timeout": 15}
        if not self.whole_playlist:
            opts["noplaylist"] = True
        else:
            opts["extract_flat"] = "in_playlist"
        self._apply_cookies(opts)
        try:
            with yt_dlp.YoutubeDL(opts) as ydl:
                return ydl.extract_info(self.url, download=False)
        except Exception as e:
            txt = str(e)
            if self.browser not in NO_COOKIE_VALUES or self.cookies_file:
                self.logLine.emit("Куки не помогли получить данные: " + txt,
                                  "WARN")
            return None

    def _probe_first_entry(self, entry):
        if not entry:
            return None
        first_url = entry.get("url") or entry.get("webpage_url")
        if not first_url:
            return None
        opts = {"quiet": True, "no_warnings": True, "skip_download": True,
                "noplaylist": True, "socket_timeout": 15}
        self._apply_cookies(opts)
        try:
            with yt_dlp.YoutubeDL(opts) as ydl:
                return ydl.extract_info(first_url, download=False)
        except Exception:
            return None

    def _probe_expected_path(self, info=None):
        if self.whole_playlist:
            return None
        fname_tmpl = (f"{sanitize_filename(self.custom_title)}.%(ext)s"
                      if self.custom_title else self.filename_template)
        outtmpl = os.path.join(self.download_path, fname_tmpl)
        try:
            if info is None:
                info = self._probe_info()
            if info:
                with yt_dlp.YoutubeDL(
                        {"outtmpl": outtmpl, "quiet": True}) as ydl:
                    return ydl.prepare_filename(info)
        except Exception:
            pass
        try:
            name = os.path.basename(urlsplit(self.url).path)
            if name:
                return os.path.join(self.download_path,
                                    sanitize_filename(name))
        except Exception:
            pass
        return None

    def _find_existing(self, expected_path):
        try:
            base = os.path.splitext(
                os.path.basename(expected_path))[0].lower()
            new_ext = os.path.splitext(expected_path)[1].lower()
            new_is_audio = new_ext in AUDIO_EXTENSIONS
            matches = []
            for name in os.listdir(self.download_path):
                stem, ext = os.path.splitext(name)
                ext = ext.lower()
                if not ext:
                    continue
                if (ext in AUDIO_EXTENSIONS) != new_is_audio:
                    continue
                if stem.lower() == base:
                    matches.append(os.path.join(self.download_path, name))
            return matches
        except OSError:
            return []

    def _rename_old_files(self, paths):
        for p in paths:
            base, ext = os.path.splitext(p)
            new = base + " (старая копия)" + ext
            i = 1
            while os.path.exists(new):
                new = f"{base} (старая копия {i}){ext}"
                i += 1
            try:
                os.rename(p, new)
                self.logLine.emit(
                    f"Старый файл переименован: {os.path.basename(new)}",
                    "WARN")
            except OSError:
                pass

    def _resolve_duplicate(self, preset, info):
        expected = self._probe_expected_path(info)
        if expected:
            self._expected_path = expected
        if preset is not None and preset.get("kind") == "thumbnail":
            return None, "default"
        if not expected:
            return None, "default"
        stem_key = os.path.splitext(os.path.basename(expected))[0].lower()
        existing = self._find_existing(expected)
        if not existing:
            self.queue_seen_stems.add(stem_key)
            return None, "default"

        if self.conflict_mode == "keep_all":
            self._rename_old_files(existing)
            self.queue_seen_stems.add(stem_key)
            return ({"keepvideo": True} if preset is not None
                    and preset["kind"].startswith("audio") else {}), "default"

        if self.conflict_mode == "smart_queue" and \
                stem_key in self.queue_seen_stems:
            self._rename_old_files(existing)
            return ({"keepvideo": True} if preset is not None
                    and preset["kind"].startswith("audio") else {}), "default"

        self.queue_seen_stems.add(stem_key)
        title = os.path.splitext(os.path.basename(expected))[0]
        names = "\n".join(" • " + os.path.basename(p) for p in existing[:4])
        if len(existing) > 4:
            names += f"\n • ...и ещё {len(existing) - 4}"
        message = (f"Такой файл уже есть в папке сохранения:\n"
                   f"«{title}»\n\nНайдено:\n{names}\n\nЧто сделать?")
        options = [
            ("overwrite", "Перезаписать: удалить старый и скачать заново"),
            ("keepboth", "Сохранить оба файла (старый будет переименован)"),
        ]
        if self.batch_conflict_action in ("overwrite", "keepboth"):
            choice = self.batch_conflict_action
        else:
            res = self._ask(self.choiceRequested,
                            "Файл уже существует", message, options)
            if res is None:
                return None, "cancel"
            if isinstance(res, tuple):
                choice, apply_all = res
                if apply_all and choice:
                    self.batch_conflict_action = choice
            else:
                choice = res
        if choice == "overwrite":
            return {"overwrites": True}, "default"
        self._rename_old_files(existing)
        return ({"keepvideo": True} if preset is not None
                and preset["kind"].startswith("audio") else {}), "default"

    def run(self):
        error, cancelled, preset = None, False, None
        try:
            ffmpeg_dir = self._ensure_ffmpeg()
            info = None
            if self.was_video:
                self.statusChanged.emit("Получаю информацию о видео...",
                                        "#555555")
                info = self._probe_info()
                if info is None:
                    self.logLine.emit(
                        "Данные о видео не получены. Используйте куки "
                        "(файл cookies.txt надёжнее всего).", "WARN")
                else:
                    if info.get("title"):
                        self.infoReady.emit(info["title"])
                    author = info.get("uploader") or info.get("channel") or ""
                    if author:
                        self.uploaderReady.emit(author)
                probe_info = info
                if self.whole_playlist and info and info.get("entries"):
                    entries = [e for e in info["entries"] if e]
                    if entries:
                        probe_info = self._probe_first_entry(entries[0])
                        n = len(info.get("entries") or [])
                        self.logLine.emit(
                            f"Плейлист: {n} роликов. Качество выбрано "
                            "по первому.", "DL")
                presets = build_presets(probe_info)
                if info and info.get("title"):
                    self.statusChanged.emit(
                        f"Выбор качества: {info['title'][:60]}", "#555555")
                default_index = 0
                if self.last_quality_label:
                    for i, p in enumerate(presets):
                        if p.get("base", p["label"]) == self.last_quality_label:
                            default_index = i
                            break
                idx = self._ask(self.qualityRequested, presets, default_index,
                                info)
                if idx is None or idx < 0:
                    cancelled = True
                else:
                    preset = presets[idx]
            else:
                self.statusChanged.emit(
                    "Загрузка файла без перекодирования...", "#555555")
            if not cancelled:
                raw_title = (info.get("title") if info else "") or ""
                if not raw_title and not self.was_video:
                    raw_title = unquote(
                        os.path.splitext(os.path.basename(urlsplit(self.url).path))[0]
                    )
                if not self.whole_playlist and is_generic_title(raw_title, self.url):
                    cat = detect_media_category(preset, self.url, info)
                    self.custom_title = next_numbered_title(
                        self.download_path, cat, self.reserved_titles)
                    self.infoReady.emit(self.custom_title)
                    self.logLine.emit(
                        f"Название отсутствует — назначено имя: «{self.custom_title}»", "DL")
                elif not self.was_video and raw_title:
                    self.custom_title = sanitize_filename(raw_title)

                if preset is not None and preset.get("kind") == "thumbnail":
                    self.statusChanged.emit("Скачиваю обложку...", "#1a6b1a")
                elif self.whole_playlist:
                    self.statusChanged.emit("Загрузка плейлиста...", "#1a6b1a")
                else:
                    self.statusChanged.emit("Загрузка...", "#1a6b1a")
                extra, action = self._resolve_duplicate(preset, info)
                if action == "cancel":
                    cancelled = True
                else:
                    self._download_with_retries(preset, ffmpeg_dir,
                                                extra or {})
        except DownloadCancelledLocal:
            cancelled = True
        except Exception as e:
            error = str(e)
        self.finished2.emit(error or "", self._expected_path, cancelled)

    def _retry_pause(self):
        for _ in range(DOWNLOAD_RETRY_DELAY_SEC * 10):
            if self._cancelled:
                raise DownloadCancelledLocal()
            time.sleep(0.1)

    def _strip_stream_suffix(self, path):
        base = os.path.splitext(path)[0]
        return re.sub(r"\.f\d+$", "", base)

    def _find_downloaded_file(self):
        if not self._expected_path:
            return None
        base = self._strip_stream_suffix(self._expected_path)
        video_exts = (".mp4", ".mkv", ".webm", ".mov", ".m4v", ".avi", ".ts")
        for ext in video_exts:
            p = base + ext
            if os.path.isfile(p):
                return p
        folder = os.path.dirname(base)
        prefix = os.path.basename(base)
        if folder and prefix and os.path.isdir(folder):
            candidates = []
            try:
                for name in os.listdir(folder):
                    low = name.lower()
                    if name.startswith(prefix) and low.endswith(video_exts):
                        full = os.path.join(folder, name)
                        if os.path.isfile(full):
                            candidates.append(full)
            except OSError:
                pass
            if candidates:
                candidates.sort(key=lambda p: os.path.getmtime(p), reverse=True)
                return candidates[0]
        return None

    def _file_has_audio(self, path):
        if not path or not os.path.isfile(path):
            return False
        if not self.ffmpeg_dir:
            return None
        exe = ffprobe_exe_path(self.ffmpeg_dir)
        if not os.path.isfile(exe):
            return None
        flags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
        try:
            out = subprocess.run(
                [exe, "-v", "error", "-select_streams", "a",
                 "-show_entries", "stream=codec_type",
                 "-of", "default=noprint_wrappers=1:nokey=1", path],
                capture_output=True, text=True, timeout=60,
                creationflags=flags)
        except Exception:
            return None
        return "audio" in (out.stdout or "").lower()

    def _remove_file_quiet(self, path):
        if not path:
            return
        for cand in (path, path + ".part", self._strip_stream_suffix(path)):
            try:
                if os.path.isfile(cand):
                    os.remove(cand)
            except OSError:
                pass

    def _ytdlp_command(self):
        binary = find_ytdlp_binary()
        if binary:
            return [binary]
        if not IS_FROZEN:
            return [sys.executable, "-m", "yt_dlp"]
        return None

    def _download_with_retries(self, preset, ffmpeg_dir, extra):
        is_video = preset is not None and preset.get("kind") == "video"
        attempt = 0
        while True:
            attempt += 1
            try:
                cmd = self._ytdlp_command()
                if cmd is None:
                    self._download_with_lib(preset, ffmpeg_dir, extra)
                else:
                    self._download_with_subprocess(preset, ffmpeg_dir,
                                                   extra, cmd=cmd)
            except DownloadCancelledLocal:
                raise
            except Exception as e:
                if self._cancelled:
                    raise DownloadCancelledLocal()
                if attempt >= MAX_DOWNLOAD_ATTEMPTS:
                    raise RuntimeError(
                        "Не удалось скачать файл за "
                        f"{MAX_DOWNLOAD_ATTEMPTS} попыток (последняя "
                        f"ошибка: {e}).")
                self.logLine.emit(
                    f"Попытка {attempt} из {MAX_DOWNLOAD_ATTEMPTS}: "
                    f"ошибка ({e}), повторяю через "
                    f"{DOWNLOAD_RETRY_DELAY_SEC} сек...", "WARN")
                self._retry_pause()
                continue
            if is_video and not self.whole_playlist:
                check_path = self._find_downloaded_file()
                if check_path is not None and \
                        self._file_has_audio(check_path) is False:
                    self._remove_file_quiet(check_path)
                    if attempt >= MAX_DOWNLOAD_ATTEMPTS:
                        raise RuntimeError(
                            "Не удалось скачать видео со звуком за "
                            f"{MAX_DOWNLOAD_ATTEMPTS} попыток.")
                    self.logLine.emit(
                        f"Попытка {attempt} из {MAX_DOWNLOAD_ATTEMPTS}: "
                        "аудиодорожка не скачалась, повторяю...", "WARN")
                    self._retry_pause()
                    continue
            break

    def _download_with_lib(self, preset, ffmpeg_dir, extra):
        opts = {
            "progress_hooks": [self._progress_hook],
            "logger": self,
            "noprogress": True,
            "socket_timeout": 30,
            "retries": 10,
            "fragment_retries": 10,
            "file_access_retries": 5,
            "extractor_retries": 5,
            "retry_sleep_functions": {"http": retry_sleep_seconds,
                                      "fragment": retry_sleep_seconds},
            "sleep_interval_requests": 1,
            
        }
        if self.rate_limit_bytes > 0:
            opts["ratelimit"] = self.rate_limit_bytes
        if self.whole_playlist:
            opts["outtmpl"] = os.path.join(
                self.download_path,
                "%(playlist_title)s/%(playlist_index)03d - " + self.filename_template)
        else:
            fname_tmpl = (f"{sanitize_filename(self.custom_title)}.%(ext)s"
                          if self.custom_title else self.filename_template)
            opts["outtmpl"] = os.path.join(self.download_path, fname_tmpl)
            opts["noplaylist"] = True
        if preset is not None and preset["kind"] == "video":
            opts["merge_output_format"] = "mp4"
            opts["remux_video"] = "mp4"
            opts["format_sort"] = ["ext:mp4"]
        if ffmpeg_dir:
            opts["ffmpeg_location"] = ffmpeg_dir
        self._apply_cookies(opts)
        if preset is not None:
            opts.update(preset["opts"])
        if self.sponsorblock:
            pps = list(opts.get("postprocessors") or [])
            pps.append({"key": "SponsorBlock",
                        "categories": ["sponsor", "selfpromo", "interaction"]})
            pps.append({"key": "ModifyChapters",
                        "remove_sponsor_segments": ["sponsor", "selfpromo", "interaction"]})
            opts["postprocessors"] = pps
        s_sec = parse_timecode(self.trim_start)
        e_sec = parse_timecode(self.trim_end)
        if s_sec is not None or e_sec is not None:
            from yt_dlp.utils import download_range_func
            opts["download_ranges"] = download_range_func(
                None, [(s_sec or 0.0, e_sec or float("inf"))])
            opts["force_keyframes_at_cuts"] = True

        def _entry_filter(info_dict, *, incomplete=False):
            dur = info_dict.get("duration") or 0
            if self.min_duration_min > 0 and dur and dur < self.min_duration_min * 60:
                return f"Пропуск: короче {self.min_duration_min} мин"
            if self.max_duration_min > 0 and dur and dur > self.max_duration_min * 60:
                return f"Пропуск: длиннее {self.max_duration_min} мин"
            if self.reject_words:
                title_low = (info_dict.get("title") or "").lower()
                for w in [x.strip().lower() for x in self.reject_words.split(",") if x.strip()]:
                    if w in title_low:
                        return f"Пропуск по стоп-слову: {w}"
            return None

        opts["match_filter"] = _entry_filter
        if self.days_limit > 0:
            cutoff = (datetime.now() - timedelta(days=self.days_limit)).strftime("%Y%m%d")
            opts["dateafter"] = cutoff

        opts.update(extra)
        with yt_dlp.YoutubeDL(opts) as ydl:
            ydl.download([self.url])

    def debug(self, msg):
        if not msg.startswith("[debug]"):
            self.logLine.emit(msg, "DL")

    def warning(self, msg):
        self.logLine.emit(msg, "WARN")

    def error(self, msg):
        self.logLine.emit(msg, "ERROR")

    def _progress_hook(self, d):
        if self._cancelled:
            raise DownloadCancelledLocal()
        if d.get("filename"):
            self._expected_path = d["filename"]
        if d["status"] == "downloading":
            total = d.get("total_bytes") or d.get("total_bytes_estimate") or 0
            done = d.get("downloaded_bytes") or 0
            pct = min(done / total * 100.0, 100.0) if total else 0.0
            parts = []
            if d.get("speed"):
                parts.append(f"{d['speed'] / 1048576:.1f} МБ/с")
                self.speedChanged.emit(d["speed"] / 1048576.0)
            if d.get("eta"):
                parts.append(f"осталось ~{d['eta']} с")
            self.progressChanged.emit(pct, ", ".join(parts))
        elif d["status"] == "finished":
            self.progressChanged.emit(100.0, "обработка...")

    def _download_with_subprocess(self, preset, ffmpeg_dir, extra,
                                  cmd=None):
        if cmd is None:
            cmd = [sys.executable, "-m", "yt_dlp"]
        cmd = list(cmd) + [
            "--newline",
            "-P", self.download_path,
            "--no-color",
            "--socket-timeout", "30",
            "--retries", "10",
            "--fragment-retries", "10",
            "--file-access-retries", "5",
            "--extractor-retries", "5",
            "--sleep-requests", "1",
            "--retry-sleep", "http:linear=2:2",
            "--retry-sleep", "fragment:linear=2:2",
            
        ]
        if self.rate_limit_str:
            cmd.extend(["--limit-rate", self.rate_limit_str])
        if self.whole_playlist:
            cmd.extend([
                "-o", os.path.join(
                    self.download_path,
                    "%(playlist_title)s/%(playlist_index)03d - " + self.filename_template),
            ])
        else:
            fname_tmpl = (f"{sanitize_filename(self.custom_title)}.%(ext)s"
                          if self.custom_title else self.filename_template)
            cmd.extend([
                "--no-playlist",
                "-o", os.path.join(self.download_path, fname_tmpl),
            ])
        if preset is not None and preset["kind"] == "video":
            cmd.extend(["--merge-output-format", "mp4",
                        "--remux-video", "mp4",
                        "-S", "ext:mp4"])
        if ffmpeg_dir:
            cmd.extend(["--ffmpeg-location", ffmpeg_dir])
        cmd.extend(self._cmd_cookies())
        if extra.get("overwrites"):
            cmd.append("--force-overwrites")
        if extra.get("keepvideo"):
            cmd.append("--keep-video")
        if self.sponsorblock:
            cmd.extend(["--sponsorblock-remove", "sponsor,selfpromo,interaction"])
        if self.trim_start or self.trim_end:
            s_str = self.trim_start or "00:00:00"
            e_str = self.trim_end or "inf"
            cmd.extend(["--download-sections", f"*{s_str}-{e_str}",
                        "--force-keyframes-at-cuts"])
        filters = []
        if self.min_duration_min > 0:
            filters.append(f"duration >= {self.min_duration_min * 60}")
        if self.max_duration_min > 0:
            filters.append(f"duration <= {self.max_duration_min * 60}")
        if self.reject_words:
            for w in [x.strip() for x in self.reject_words.split(",") if x.strip()]:
                safe_w = w.replace("'", "")
                filters.append(f"title !*= '{safe_w}'")
        if filters:
            cmd.extend(["--match-filter", " & ".join(filters)])
        if self.days_limit > 0:
            cutoff = (datetime.now() - timedelta(days=self.days_limit)).strftime("%Y%m%d")
            cmd.extend(["--dateafter", cutoff])
        if preset is not None:
            cmd.extend(preset["args"])
        cmd.append(self.url)
        creationflags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
        self._proc = subprocess.Popen(
            cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
            text=True, encoding="utf-8", errors="replace",
            creationflags=creationflags)
        rc = None
        for line in self._proc.stdout:
            if self._cancelled:
                break
            line = line.rstrip()
            m_speed = re.search(r"at\s+([\d.]+)\s*(KiB|MiB|GiB)/s", line)
            if m_speed:
                mult = {"KiB": 1.0 / 1024, "MiB": 1.0,
                        "GiB": 1024.0}[m_speed.group(2)]
                self.speedChanged.emit(float(m_speed.group(1)) * mult)
            m = re.search(r"(\d+(?:\.\d+)?)%", line)
            if m:
                eta_m = ETA_RE.search(line)
                self.progressChanged.emit(
                    float(m.group(1)),
                    f"осталось ~{eta_m.group(1)}" if eta_m else "")
                continue
            if line:
                self.logLine.emit(line, "DL")
        if self._proc is not None:
            if self._cancelled:
                try:
                    self._proc.kill()
                except Exception:
                    pass
            rc = self._proc.wait()
            self._proc = None
        if self._cancelled:
            raise DownloadCancelledLocal()
        if rc not in (0, None):
            raise RuntimeError(f"yt-dlp завершился с кодом {rc}")


class UpdateCheckThread(QThread):
    logLine = Signal(str, str)
    checkFinished = Signal(str, str, str)
    updateFinished = Signal(bool, str)

    def __init__(self, mode="check", parent=None):
        super().__init__(parent)
        self.mode = mode

    def run(self):
        try:
            if self.mode == "download":
                path = download_ytdlp_binary(
                    lambda t, tag="": self.logLine.emit(t, tag))
                ver = ytdlp_binary_version(path)
                self.updateFinished.emit(True, f"yt-dlp обновлён: {ver}")
                self.checkFinished.emit(ver, ver, path)
                return
            binary = find_ytdlp_binary()
            current = ytdlp_binary_version(binary) if binary else ""
            latest = fetch_latest_ytdlp_version()
            self.checkFinished.emit(current, latest, binary)
        except Exception as e:
            if self.mode == "download":
                self.updateFinished.emit(False, f"Ошибка обновления: {e}")
            else:
                self.checkFinished.emit("", "", "")


# ----------------------------------------------------------------------------
# ConvertThread (сжатие под МБ, водяной знак, склейка Windows, обрезка)
# ----------------------------------------------------------------------------

class ConvertThread(QThread):
    logLine = Signal(str, str)
    statusChanged = Signal(str, str)
    progressChanged = Signal(int, int, float, str)
    fileDone = Signal(str, str, str)
    overallDone = Signal(bool, int, int)

    def __init__(self, jobs, ffmpeg_dir, parent=None):
        super().__init__(parent)
        self.jobs = jobs
        self.ffmpeg_dir = ffmpeg_dir
        self._cancelled = False
        self._proc = None

    def cancel(self):
        self._cancelled = True
        if self._proc is not None:
            try:
                self._proc.kill()
            except Exception:
                pass

    def _check(self):
        if self._cancelled:
            raise DownloadCancelledLocal()

    def run(self):
        ok, failed = 0, 0
        cancelled = False
        total = len(self.jobs)
        try:
            for idx, job in enumerate(self.jobs):
                self._check()
                if job.get("merge"):
                    self.statusChanged.emit(
                        f"Склейка {idx + 1} из {total}", "#555555")
                    self.logLine.emit(
                        f"Склеиваю {len(job['files'])} файлов → "
                        f"{os.path.basename(job['out'])}", "DL")
                    try:
                        dst = self._merge_job(job, idx, total)
                        ok += 1
                        self.fileDone.emit(job["out"], dst, "")
                        self.logLine.emit(
                            f"Готово: {os.path.basename(dst)}", "DL")
                    except DownloadCancelledLocal:
                        raise
                    except Exception as e:
                        failed += 1
                        self.fileDone.emit(job["out"], "", str(e))
                        self.logLine.emit(f"ОШИБКА склейки: {e}", "ERROR")
                    continue
                src = job.get("src", "")
                fmt = job.get("fmt", "")
                name = os.path.basename(src)
                label = next((lbl for code, lbl in CONVERT_FORMATS
                              if code == fmt), fmt)
                self.statusChanged.emit(
                    f"Конвертация {idx + 1} из {total}: {name}", "#555555")
                self.logLine.emit(
                    f"Конвертирую ({idx + 1}/{total}): {name} → {label}",
                    "DL")
                try:
                    dst = self._convert_one(job, idx, total)
                    ok += 1
                    self.fileDone.emit(src, dst, "")
                    self.logLine.emit(
                        f"Готово: {name} → {os.path.basename(dst)}", "DL")
                except DownloadCancelledLocal:
                    raise
                except Exception as e:
                    failed += 1
                    self.fileDone.emit(src, "", str(e))
                    self.logLine.emit(f"ОШИБКА ({name}): {e}", "ERROR")
        except DownloadCancelledLocal:
            cancelled = True
        self.overallDone.emit(cancelled, ok, failed)

    def _convert_one(self, job, idx, total):
        src = job["src"]
        fmt = job["fmt"]
        out_dir = job["out_dir"]
        start = job.get("start", "")
        end = job.get("end", "")
        volume = job.get("volume")
        fade = bool(job.get("fade"))
        audio_replace = job.get("audio_replace", "") or ""
        audio_mode = job.get("audio_mode", "replace") or "replace"
        target_mb = float(job.get("target_mb") or 0)
        watermark = (job.get("watermark") or "").strip()

        if not os.path.isfile(src):
            raise RuntimeError("файл не найден")
        out_ext = CONVERT_EXT[fmt]
        src_ext = os.path.splitext(src)[1].lower()

        start_sec = parse_timecode(start)
        end_sec = parse_timecode(end)
        has_trim = start_sec is not None or end_sec is not None
        if start_sec is not None and end_sec is not None and \
                end_sec <= start_sec:
            raise RuntimeError("конец обрезки должен быть больше начала")

        has_audio_edit = bool(audio_replace) and os.path.isfile(audio_replace)
        has_volume = volume is not None and abs(volume - 1.0) > 0.01
        has_fade = fade
        has_audio_filters = has_volume or has_fade

        same_ext_allowed = fmt in ("jpg", "mp4_small", "mp4_vertical")
        if src_ext == out_ext and not same_ext_allowed and not has_trim \
                and not has_audio_edit and not has_audio_filters \
                and target_mb <= 0 and not watermark:
            raise RuntimeError(
                f"исходник уже {out_ext} — конвертация не требуется")

        stem = os.path.splitext(os.path.basename(src))[0]
        if has_trim:
            stem += "_trim"
        if has_audio_edit:
            stem += "_audio"
        if target_mb > 0:
            stem += f"_{int(target_mb)}mb"
        dst = unique_output_path(out_dir, stem, out_ext)
        os.makedirs(out_dir, exist_ok=True)

        step_based = fmt in IMAGE_GIF_FORMATS and not has_audio_edit \
            and not has_audio_filters
        if step_based:
            self.progressChanged.emit(
                idx, total, idx / total * 100.0, f"Файл {idx + 1} из {total}")

        exe = ffmpeg_exe_path(self.ffmpeg_dir)
        vf_args, codec_args, extra_args = build_ffmpeg_args(fmt)
        vf_args = list(vf_args)
        codec_args = list(codec_args)

        total_sec = probe_media_duration(src, self.ffmpeg_dir)
        if has_trim:
            if start_sec is not None and end_sec is not None:
                total_sec = end_sec - start_sec
            elif end_sec is not None:
                total_sec = end_sec
            elif start_sec is not None and total_sec:
                total_sec = max(0.1, total_sec - start_sec)

        if target_mb > 0 and fmt in VIDEO_TARGETS and fmt != "gif":
            dur = total_sec or 60.0
            total_kbps = max(250, int((target_mb * 8192) / max(dur, 1.0)))
            video_kbps = max(150, total_kbps - 128)
            codec_args = [
                "-c:v", "libx264", "-b:v", f"{video_kbps}k",
                "-maxrate", f"{int(video_kbps * 1.2)}k",
                "-bufsize", f"{video_kbps * 2}k",
                "-preset", "veryfast", "-pix_fmt", "yuv420p",
                "-c:a", "aac", "-b:a", "128k", "-movflags", "+faststart",
            ]

        if watermark and fmt in VIDEO_TARGETS and fmt != "gif":
            safe_wm = watermark.replace(":", "\\:").replace("'", "")
            draw = (f"drawtext=text='{safe_wm}':fontcolor=white@0.8:"
                    "fontsize=24:box=1:boxcolor=black@0.45:boxborderw=6:"
                    "x=w-tw-20:y=h-th-20")
            if "-vf" in vf_args:
                idx_vf = vf_args.index("-vf")
                vf_args[idx_vf + 1] = vf_args[idx_vf + 1] + "," + draw
            elif "-filter_complex" not in vf_args:
                vf_args.extend(["-vf", draw])

        cmd = [exe, "-y"]
        if start_sec is not None:
            cmd += ["-ss", f"{start_sec:.3f}"]
        if end_sec is not None and start_sec is not None:
            dur = end_sec - start_sec
            cmd += ["-t", f"{dur:.3f}"]
        elif end_sec is not None:
            cmd += ["-to", f"{end_sec:.3f}"]
        cmd += ["-i", src]
        if has_audio_edit:
            cmd += ["-i", audio_replace]

        audio_filter_chain = []
        if has_volume:
            audio_filter_chain.append(f"volume={volume:.2f}")
        if has_fade:
            dur_total = total_sec or 0.0
            fade_out_st = max(0.0, dur_total - 2.0) if dur_total > 2.0 else 0.0
            audio_filter_chain.append("afade=t=in:st=0:d=2")
            if dur_total > 2.0:
                audio_filter_chain.append(
                    f"afade=t=out:st={fade_out_st:.3f}:d=2")
        audio_filter_str = ",".join(audio_filter_chain)

        extra_for_audio = []
        if has_audio_edit:
            if audio_mode == "replace":
                extra_for_audio += ["-map", "0:v:0", "-map", "1:a:0"]
            else:
                extra_for_audio += ["-filter_complex",
                                    "[0:a][1:a]amix=inputs=2:duration=first:"
                                    "dropout_transition=2[aout]",
                                    "-map", "0:v:0", "-map", "[aout]"]
            extra_for_audio += ["-shortest"]

        if audio_filter_str and not (has_audio_edit and audio_mode == "mix"):
            cmd += ["-af", audio_filter_str]

        cmd += vf_args + extra_for_audio + codec_args + extra_args
        cmd.extend(["-progress", "pipe:1", "-nostats", dst])

        flags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
        self._proc = subprocess.Popen(
            cmd, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
            text=True, encoding="utf-8", errors="replace",
            creationflags=flags)

        try:
            for line in self._proc.stdout:
                self._check()
                if not step_based:
                    sec = parse_ffmpeg_out_time(line.rstrip())
                    if sec is not None and total_sec:
                        pct = min(sec / total_sec * 100.0, 100.0)
                        self.progressChanged.emit(
                            idx, total, pct, f"Файл {idx + 1} из {total}")
            self._proc.wait()
        finally:
            proc = self._proc
            self._proc = None
        self._check()
        rc = proc.returncode
        if rc not in (0, None):
            try:
                if os.path.isfile(dst):
                    os.remove(dst)
            except OSError:
                pass
            raise RuntimeError(f"ffmpeg завершился с кодом {rc}")
        if not os.path.isfile(dst):
            raise RuntimeError("выходной файл не создан")
        if step_based:
            self.progressChanged.emit(
                idx, total, (idx + 1) / total * 100.0,
                f"Файл {idx + 1} из {total}")
        return dst

    def _merge_job(self, job, idx, total):
        files = [f for f in job.get("files", []) if os.path.isfile(f)]
        if not files:
            raise RuntimeError("нет файлов для склейки")
        out = job["out"]
        os.makedirs(os.path.dirname(out) or ".", exist_ok=True)
        exe = ffmpeg_exe_path(self.ffmpeg_dir)
        flags = subprocess.CREATE_NO_WINDOW if os.name == "nt" else 0
        tmpdir = tempfile.mkdtemp(prefix="merge_")
        try:
            norm_files = []
            for k, f in enumerate(files):
                self._check()
                norm = os.path.join(tmpdir, f"part_{k:03d}.mp4")
                cmd = [exe, "-y", "-i", f,
                       "-vf",
                       "scale=1280:720:force_original_aspect_ratio=decrease,"
                       "pad=1280:720:(ow-iw)/2:(oh-ih)/2,setsar=1,fps=30",
                       "-c:v", "libx264", "-crf", "22", "-preset", "veryfast",
                       "-pix_fmt", "yuv420p",
                       "-c:a", "aac", "-b:a", "128k", "-ar", "44100",
                       "-ac", "2",
                       "-movflags", "+faststart",
                       norm]
                self.progressChanged.emit(
                    idx, total, (k / max(1, len(files))) * 100.0,
                    f"Подготовка {k + 1} из {len(files)}")
                proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL,
                                        stderr=subprocess.DEVNULL,
                                        creationflags=flags)
                self._proc = proc
                proc.wait()
                self._proc = None
                self._check()
                if proc.returncode != 0 or not os.path.isfile(norm):
                    raise RuntimeError(
                        f"не удалось привести к общим параметрам: "
                        f"{os.path.basename(f)}")
                norm_files.append(norm)
            lst = os.path.join(tmpdir, "list.txt")
            with open(lst, "w", encoding="utf-8") as f:
                for p in norm_files:
                    safe_p = p.replace("\\", "/").replace("'", "'\\''")
                    f.write(f"file '{safe_p}'\n")
            cmd = [exe, "-y", "-f", "concat", "-safe", "0", "-i", lst,
                   "-c", "copy", "-movflags", "+faststart", out]
            self.progressChanged.emit(
                idx, total, 95.0, f"Склейка {len(files)} файлов")
            proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL,
                                    stderr=subprocess.PIPE,
                                    text=True, encoding="utf-8",
                                    errors="replace", creationflags=flags)
            self._proc = proc
            _out, err = proc.communicate()
            self._proc = None
            self._check()
            if proc.returncode != 0 or not os.path.isfile(out):
                tail = (err or "")[-400:]
                raise RuntimeError(f"ffmpeg concat failed: {tail}")
            self.progressChanged.emit(
                idx, total, 100.0, f"Готово {idx + 1} из {total}")
            return out
        finally:
            shutil.rmtree(tmpdir, ignore_errors=True)
# ----------------------------------------------------------------------------
# Главное окно и точка входа
# ----------------------------------------------------------------------------

class AboutDialog(QDialog):
    """Окно «О программе»: возможности, версия и горячие клавиши."""

    def __init__(self, settings, parent=None):
        super().__init__(parent)
        self.settings = settings
        self.setWindowTitle("О программе — " + APP_NAME)
        self.setMinimumWidth(500)

        layout = QVBoxLayout(self)

        title = QLabel(f"{APP_NAME}  •  версия {APP_VERSION}")
        title.setStyleSheet("font-size: 14pt; font-weight: bold;")
        layout.addWidget(title)

        about_text = QLabel(
            "Универсальный медиа-комбайн с движком yt-dlp, ffmpeg и локальным ИИ.\n\n"
            "Что нового в версии 2.0:\n"
            "  • Локальные ИИ-модели (Google Gemma 3/4, Qwen 2.5, DeepSeek-R1) + Чат с видео\n"
            "  • Сетевой модуль: HTTP/SOCKS5 прокси + туннель по ссылке (vless/vmess/trojan)\n"
            "  • Фильтры плейлистов (длительность, дата, стоп-слова) и шаблоны имён файлов\n"
            "  • Массовый парсер картинок и медиафайлов с любой веб-страницы\n"
            "  • Планировщик по расписанию, ограничитель скорости и автовыключение ПК\n"
            "  • Праздничные темы (Новый год, Хэллоуин, Осень, Сакура, Матрица)\n"
            "    и живая физика частиц (снег, листья с коллизиями на кнопках и мышкой)\n"
            "  • Скриншоты кадра, раскадровка 4×4, повтор A-B, сжатие под МБ и водяной знак")
        about_text.setWordWrap(True)
        layout.addWidget(about_text)

        hotkeys = QLabel(
            "Горячие клавиши:\n"
            "  Ctrl+Enter — начать загрузку\n"
            "  Ctrl+F — перейти к поиску\n"
            "  Ctrl+L — очистить логи\n"
            "  Ctrl+P — открыть плеер\n"
            "  Space — пауза/воспроизведение в плеере\n"
            "  Esc — отменить текущую задачу")
        hotkeys.setWordWrap(True)
        layout.addWidget(hotkeys)

        layout.addStretch(1)

        self.dont_show = QCheckBox("Больше не показывать при запуске")
        show_on_start = self.settings.value("show_about_on_start", "true")
        self.dont_show.setChecked(str(show_on_start).lower()
                                  in ("false", "0"))
        self.dont_show.toggled.connect(self._save_dont_show)
        layout.addWidget(self.dont_show)

        buttons = QHBoxLayout()
        buttons.addStretch()
        btn_close = QPushButton("Закрыть")
        btn_close.clicked.connect(self.accept)
        buttons.addWidget(btn_close)
        layout.addLayout(buttons)

    def _save_dont_show(self, checked):
        self.settings.setValue("show_about_on_start", not checked)
        self.settings.sync()


class MainWindow(QMainWindow):
    """Главное окно: Загрузчик / Поиск / Конвертер / Плеер / Любимые авторы / Браузер."""

    def __init__(self):
        super().__init__()
        self.setWindowTitle(tr("app_title"))
        self.resize(880, 840)
        self.setAcceptDrops(True)
        QSettings.setDefaultFormat(QSettings.IniFormat)
        self.settings = QSettings(ORG_NAME, "App")
        self.download_path = self.settings.value("download_path", "") or \
            self._default_download_dir()
        self.browser = self.settings.value("browser", "нет")
        self.cookies_file = self.settings.value("cookies_file", "") or ""
        self.last_quality_label = self.settings.value("last_quality", "")
        self.dark_theme = self.settings.value("dark_theme", "false") \
            in ("true", True)
        self.accent_color = self.settings.value("accent_color", "#3fa63f")
        self.custom_bg = self.settings.value("custom_bg", "")
        self.custom_text = self.settings.value("custom_text", "")
        self.auto_sort = self.settings.value("auto_sort", "false") \
            in ("true", True)
        self.sort_submode = self.settings.value("sort_submode", "category")
        if self.sort_submode not in SORT_SUBMODES:
            self.sort_submode = "category"
        self.conflict_mode = self.settings.value("conflict_mode", "ask")
        if self.conflict_mode not in CONFLICT_MODES:
            self.conflict_mode = "ask"
        self.sponsorblock_enabled = self.settings.value(
            "sponsorblock", "false") in ("true", True)
        self.watch_clipboard = self.settings.value("watch_clipboard", "true") \
            in ("true", True)
        self.ask_summary = self.settings.value("ask_summary", "true") \
            in ("true", True)
        self.show_about_on_start = self.settings.value(
            "show_about_on_start", "true") in ("true", True)
        self.auto_update_components = self.settings.value(
            "auto_update_components", "true") in ("true", True)

        self.holiday_theme = self.settings.value("holiday_theme", "none")
        if self.holiday_theme not in HOLIDAY_THEMES:
            self.holiday_theme = "none"
        self.particle_effect = self.settings.value("particle_effect", "none")
        if self.particle_effect not in PARTICLE_EFFECTS:
            self.particle_effect = "none"
        self.particle_density = int(self.settings.value("particle_density", 45))
        self.particle_physics = self.settings.value(
            "particle_physics", "true") in ("true", True)

        self.net_manager = NetworkTunnelManager()
        self._restore_network_settings()

        self.update_thread = None
        self.search_all_results = []
        self.search_page = 0
        self.summary_thread = None
        self.summary_dialog = None
        self.last_title = ""
        self.last_uploader = ""
        self.pending_jobs = []
        self.total_jobs = 0
        self.batch_conflict_action = None
        self.queue_seen_stems = set()
        self.reserved_titles = set()
        self.completed_jobs = 0
        self.failed_jobs = 0
        self.active_worker = None
        self.current_url = ""
        self._cancelling = False
        self.whole_playlist = self.settings.value("whole_playlist", "false") \
            in ("true", True)
        self.convert_same_dir = self.settings.value("convert_same_dir",
                                                    "true") in ("true", True)
        self.convert_dir = self.settings.value("convert_dir", "") or \
            self.download_path
        self.convert_thread = None
        self.search_thread = None
        self.author_probe_thread = None
        self._last_clip = QApplication.clipboard().text()
        self.player_widget = None
        self._last_saved_path = ""
        self.favorite_authors = load_favorite_authors(self.settings)
        self.author_feed_thread = None
        self._fav_auto_mode = False
        self.browser_view = None
        self.browser_profile = None
        self.browser_page = None

        self._setup_ui()
        self._setup_menu()
        self._setup_tray()
        self._setup_shortcuts()

        self.overlay = SeasonalOverlayWidget(self)
        self.overlay.setGeometry(self.rect())
        self.overlay.set_physics_enabled(self.particle_physics)
        self.overlay.set_effect(self.particle_effect, self.particle_density)
        self.tabs.currentChanged.connect(self._on_tab_changed)

        self._apply_theme()
        self._update_free_space()

        self._sched_timer = QTimer(self)
        self._sched_timer.setInterval(5000)
        self._sched_timer.timeout.connect(self._check_schedule_timer)
        self._sched_timer.start()

        self._fav_auto_timer = QTimer(self)
        self._fav_auto_timer.setInterval(3600 * 1000)
        self._fav_auto_timer.timeout.connect(self._fav_auto_check_tick)
        self._fav_auto_timer.start()

        QApplication.clipboard().dataChanged.connect(self._watch_clipboard)
        self._prefill_from_clipboard()
        self._log("Программа запущена. Папка сохранения: " +
                  self.download_path, "DL")
        threading.Thread(target=yt_dlp._load, daemon=True).start()
        if self.show_about_on_start:
            QTimer.singleShot(300, self._show_about)

    def _restore_network_settings(self):
        mode = self.settings.value("net_mode", "direct")
        try:
            if mode == "proxy":
                purl = (self.settings.value("net_proxy_url", "") or "").strip()
                if purl:
                    self.net_manager.start_manual_proxy(purl)
            elif mode == "tunnel":
                uri = (self.settings.value("net_tunnel_uri", "") or "").strip()
                if uri:
                    self.net_manager.start_tunnel_from_uri(uri)
        except Exception:
            pass

    def _on_tab_changed(self, idx):
        if idx == 5 and HAS_WEBENGINE and not getattr(self, "_browser_loaded", True):
            self._browser_loaded = True
            _ensure_webengine()
            if QWebEngineView is not None and self.browser_view is None:
                self.browser_profile = QWebEngineProfile("UniversalDownloaderProfile", self)
                self.browser_profile.downloadRequested.connect(self._browser_download_requested)
                self.browser_page = QWebEnginePage(self.browser_profile, self)
                self.browser_view = QWebEngineView(self)
                self.browser_view.setPage(self.browser_page)
                self.browser_view.urlChanged.connect(self._browser_url_changed)
                self.browser_view.loadFinished.connect(self._browser_load_finished)
                self._br_layout.addWidget(self.browser_view, 1)
            if self.browser_view is not None:
                self.browser_view.setUrl(QUrl(BROWSER_HOME_URL))
        if getattr(self, "overlay", None) is not None:
            self.overlay.clear_settled()
            self.overlay._scan_colliders()
            self.overlay.raise_()

    def resizeEvent(self, event):
        super().resizeEvent(event)
        if getattr(self, "overlay", None) is not None:
            self.overlay.setGeometry(self.rect())
            self.overlay.raise_()

    def _default_download_dir(self):
        for p in (os.path.join(os.path.expanduser("~"), "Downloads"),
                  os.path.expanduser("~")):
            try:
                os.makedirs(p, exist_ok=True)
                if os.access(p, os.W_OK):
                    return p
            except Exception:
                continue
        return os.getcwd()

    def _save_settings(self):
        self.settings.setValue("download_path", self.download_path)
        self.settings.setValue("browser", self.browser_combo.currentText())
        self.settings.setValue("cookies_file", self.cookies_file)
        self.settings.setValue("last_quality", self.last_quality_label)
        self.settings.setValue("dark_theme", self.dark_theme)
        self.settings.setValue("accent_color", self.accent_color)
        self.settings.setValue("custom_bg", self.custom_bg)
        self.settings.setValue("custom_text", self.custom_text)
        self.settings.setValue("auto_sort", self.auto_sort)
        self.settings.setValue("sort_submode", self.sort_submode)
        self.settings.setValue("conflict_mode", self.conflict_mode)
        self.settings.setValue("sponsorblock", self.sponsorblock_enabled)
        self.settings.setValue("watch_clipboard", self.watch_clipboard)
        self.settings.setValue("ask_summary", self.ask_summary)
        self.settings.setValue("whole_playlist", self.whole_playlist)
        self.settings.setValue("convert_same_dir", self.convert_same_dir)
        self.settings.setValue("convert_dir", self.convert_dir)
        self.settings.setValue("show_about_on_start", self.show_about_on_start)
        self.settings.setValue("auto_update_components",
                               self.auto_update_components)

    def _history_entries(self):
        raw = self.settings.value("history", "")
        try:
            return json.loads(raw) if raw else []
        except Exception:
            return []

    def _add_history_entry(self, url=None, file_path=""):
        entries = self._history_entries()
        entries.insert(0, {
            "title": self.last_title or (url or self.current_url)[:80],
            "url": url or self.current_url,
            "path": self.download_path,
            "file": file_path or getattr(self, "_last_saved_path", "") or "",
            "quality": self.last_quality_label or "—",
            "date": datetime.now().strftime("%d.%m %H:%M"),
        })
        self.settings.setValue("history",
                               json.dumps(entries[:50], ensure_ascii=False))

    # ----------------------------------------------------------------- UI

    def _setup_ui(self):
        central = QWidget()
        self.setCentralWidget(central)
        root = QVBoxLayout(central)
        self.tabs = QTabWidget()
        root.addWidget(self.tabs, 3)

        self.gb_logs = QGroupBox(tr("lbl_logs_group"))
        vb_logs = QVBoxLayout(self.gb_logs)
        self.log_text = QTextEdit()
        self.log_text.setReadOnly(True)
        self.log_text.setFont(QFont("Consolas"))
        self.log_text.document().setMaximumBlockCount(MAX_LOG_LINES)
        vb_logs.addWidget(self.log_text)
        hb_logs = QHBoxLayout()
        self.btn_clear_logs = QPushButton(tr("btn_clear_logs"))
        self.btn_clear_logs.clicked.connect(self.clear_logs)
        hb_logs.addWidget(self.btn_clear_logs)
        self.logs_hint = QLabel(f"Хранится последних строк: {MAX_LOG_LINES}")
        self.logs_hint.setStyleSheet("color: gray;")
        hb_logs.addWidget(self.logs_hint)
        hb_logs.addStretch()
        vb_logs.addLayout(hb_logs)
        root.addWidget(self.gb_logs, 2)

        # ================= Вкладка «Загрузчик» =================
        dl_page = QWidget()
        dl_layout = QVBoxLayout(dl_page)
        self.gb_url = QGroupBox(tr("lbl_urls_group"))
        vb_url = QVBoxLayout(self.gb_url)
        self.url_edit = QTextEdit()
        self.url_edit.setFont(QFont("Consolas"))
        self.url_edit.setPlaceholderText(tr("lbl_url_placeholder"))
        self.url_edit.setFixedHeight(80)
        vb_url.addWidget(self.url_edit)

        hb_url = QHBoxLayout()
        self.btn_load_txt = QPushButton(tr("btn_load_txt"))
        self.btn_load_txt.clicked.connect(self._load_urls_from_file)
        hb_url.addWidget(self.btn_load_txt)
        self.btn_paste_clip = QPushButton(tr("btn_paste_clip"))
        self.btn_paste_clip.clicked.connect(self._paste_from_clipboard)
        hb_url.addWidget(self.btn_paste_clip)
        self.btn_page_parser = QPushButton("Парсер картинок со страницы...")
        self.btn_page_parser.clicked.connect(self._open_page_parser)
        hb_url.addWidget(self.btn_page_parser)
        self.btn_clear_urls = QPushButton(tr("btn_clear"))
        self.btn_clear_urls.clicked.connect(self._clear_urls)
        hb_url.addWidget(self.btn_clear_urls)
        hb_url.addStretch()
        vb_url.addLayout(hb_url)

        hb_opts1 = QHBoxLayout()
        self.playlist_check = QCheckBox(tr("chk_playlist"))
        self.playlist_check.setChecked(self.whole_playlist)
        self.playlist_check.toggled.connect(self._toggle_playlist)
        hb_opts1.addWidget(self.playlist_check)

        self.sponsorblock_check = QCheckBox("Вырезать рекламу (SponsorBlock)")
        self.sponsorblock_check.setChecked(self.sponsorblock_enabled)
        self.sponsorblock_check.toggled.connect(
            lambda c: (setattr(self, "sponsorblock_enabled", bool(c)),
                       self._save_settings()))
        hb_opts1.addWidget(self.sponsorblock_check)

        hb_opts1.addWidget(QLabel("Фрагмент От:"))
        self.dl_trim_start = QLineEdit()
        self.dl_trim_start.setPlaceholderText("00:00")
        self.dl_trim_start.setFixedWidth(65)
        hb_opts1.addWidget(self.dl_trim_start)
        hb_opts1.addWidget(QLabel("До:"))
        self.dl_trim_end = QLineEdit()
        self.dl_trim_end.setPlaceholderText("01:30")
        self.dl_trim_end.setFixedWidth(65)
        hb_opts1.addWidget(self.dl_trim_end)
        hb_opts1.addStretch()
        vb_url.addLayout(hb_opts1)

        hb_filters = QHBoxLayout()
        hb_filters.addWidget(QLabel("Шаблон имени:"))
        self.tmpl_combo = QComboBox()
        for _code, label, tmpl in FILENAME_TEMPLATES:
            self.tmpl_combo.addItem(label, tmpl)
        hb_filters.addWidget(self.tmpl_combo)

        hb_filters.addWidget(QLabel("Длит. от (мин):"))
        self.filter_min_dur = QLineEdit()
        self.filter_min_dur.setPlaceholderText("0")
        self.filter_min_dur.setFixedWidth(40)
        hb_filters.addWidget(self.filter_min_dur)

        hb_filters.addWidget(QLabel("За дней:"))
        self.filter_days = QLineEdit()
        self.filter_days.setPlaceholderText("Все")
        self.filter_days.setFixedWidth(40)
        hb_filters.addWidget(self.filter_days)

        hb_filters.addWidget(QLabel("Стоп-слова:"))
        self.filter_reject = QLineEdit()
        self.filter_reject.setPlaceholderText("тизер, стрим")
        self.filter_reject.setFixedWidth(105)
        hb_filters.addWidget(self.filter_reject)
        hb_filters.addStretch()
        vb_url.addLayout(hb_filters)

        dl_layout.addWidget(self.gb_url)

        self.gb_auth = QGroupBox(tr("lbl_auth_group"))
        hb_auth = QHBoxLayout(self.gb_auth)
        self.lbl_cookies = QLabel(tr("lbl_cookies"))
        hb_auth.addWidget(self.lbl_cookies)
        self.browser_combo = QComboBox()
        self.browser_combo.addItems(SUPPORTED_BROWSERS)
        if self.browser in SUPPORTED_BROWSERS:
            self.browser_combo.setCurrentText(self.browser)
        self.browser_combo.currentTextChanged.connect(self._on_browser_change)
        hb_auth.addWidget(self.browser_combo)
        self.btn_cookie_file = QPushButton(tr("btn_pick_cookie"))
        self.btn_cookie_file.clicked.connect(self._pick_cookie_file)
        hb_auth.addWidget(self.btn_cookie_file)
        self.lbl_auth_hint = QLabel(tr("lbl_auth_hint"))
        self.lbl_auth_hint.setStyleSheet("color: gray;")
        hb_auth.addWidget(self.lbl_auth_hint)
        hb_auth.addStretch()
        dl_layout.addWidget(self.gb_auth)

        self.gb_path = QGroupBox(tr("lbl_path_group"))
        vb_path = QVBoxLayout(self.gb_path)
        hb_path = QHBoxLayout()
        self.path_display = QLineEdit(self.download_path)
        self.path_display.setReadOnly(True)
        self.path_display.setFont(QFont("Consolas"))
        hb_path.addWidget(self.path_display, 1)
        self.btn_browse = QPushButton(tr("btn_change_path"))
        self.btn_browse.clicked.connect(self._change_path)
        hb_path.addWidget(self.btn_browse)
        self.btn_open_dir = QPushButton(tr("btn_open_folder"))
        self.btn_open_dir.clicked.connect(self._open_download_dir)
        hb_path.addWidget(self.btn_open_dir)
        self.btn_sort = QPushButton(tr("btn_sort_folder"))
        self.btn_sort.clicked.connect(self.sort_folder_now)
        hb_path.addWidget(self.btn_sort)
        vb_path.addLayout(hb_path)
        self.lbl_free_space = QLabel("")
        vb_path.addWidget(self.lbl_free_space)
        dl_layout.addWidget(self.gb_path)

        self.progress = QProgressBar()
        self.progress.setRange(0, 1000)
        self.progress.setValue(0)
        self.progress.setFormat(tr("status_ready"))
        dl_layout.addWidget(self.progress)

        self.gb_speed = QGroupBox("Скорость загрузки (реальное время)")
        self.gb_speed.setCheckable(True)
        self.gb_speed.setChecked(True)
        vb_speed = QVBoxLayout(self.gb_speed)
        self.speed_graph = SpeedGraphWidget()
        vb_speed.addWidget(self.speed_graph)
        self.gb_speed.toggled.connect(
            lambda checked: self.speed_graph.setVisible(checked))
        dl_layout.addWidget(self.gb_speed)

        hb_sched = QHBoxLayout()
        hb_sched.addWidget(QLabel("Лимит скорости:"))
        self.rate_limit_combo = QComboBox()
        self.rate_limit_combo.addItem("Без лимита", ("", 0))
        self.rate_limit_combo.addItem("1 МБ/с", ("1M", 1048576))
        self.rate_limit_combo.addItem("3 МБ/с", ("3M", 3 * 1048576))
        self.rate_limit_combo.addItem("5 МБ/с", ("5M", 5 * 1048576))
        self.rate_limit_combo.addItem("10 МБ/с", ("10M", 10 * 1048576))
        hb_sched.addWidget(self.rate_limit_combo)

        hb_sched.addSpacing(10)
        self.sched_check = QCheckBox("Старт по расписанию в:")
        hb_sched.addWidget(self.sched_check)
        self.sched_time = QTimeEdit()
        self.sched_time.setDisplayFormat("HH:mm")
        self.sched_time.setEnabled(False)
        self.sched_check.toggled.connect(self.sched_time.setEnabled)
        hb_sched.addWidget(self.sched_time)

        hb_sched.addSpacing(10)
        self.shutdown_check = QCheckBox("Выключить ПК после завершения")
        hb_sched.addWidget(self.shutdown_check)
        hb_sched.addStretch()
        dl_layout.addLayout(hb_sched)

        hb_ctl = QHBoxLayout()
        self.status_label = QLabel(tr("status_ready"))
        self.status_label.setStyleSheet("color: gray;")
        hb_ctl.addWidget(self.status_label)
        hb_ctl.addStretch()
        self.btn_history = QPushButton(tr("btn_history"))
        self.btn_history.clicked.connect(self._show_history)
        hb_ctl.addWidget(self.btn_history)
        self.btn_cancel = QPushButton(tr("btn_cancel"))
        self.btn_cancel.setEnabled(False)
        self.btn_cancel.clicked.connect(self._cancel_download)
        hb_ctl.addWidget(self.btn_cancel)
        self.btn_start = QPushButton(tr("btn_start"))
        self.btn_start.clicked.connect(self._start_download)
        hb_ctl.addWidget(self.btn_start)
        dl_layout.addLayout(hb_ctl)
        dl_layout.addStretch()
        self.tabs.addTab(dl_page, tr("tab_downloader"))

        # ================= Вкладка «Поиск медиа» =================
        se_page = QWidget()
        se_layout = QVBoxLayout(se_page)
        self.gb_search = QGroupBox(tr("search_group"))
        vb_search = QVBoxLayout(self.gb_search)
        hb_search = QHBoxLayout()
        self.search_edit = QLineEdit()
        self.search_edit.setPlaceholderText(tr("search_placeholder"))
        self.search_edit.returnPressed.connect(self._search_start)
        hb_search.addWidget(self.search_edit, 1)
        self.search_source_combo = QComboBox()
        self.search_source_combo.addItem("Музыка (SoundCloud)", "soundcloud")
        self.search_source_combo.addItem("Видео и музыка (YouTube)", "youtube")
        self.search_source_combo.addItem(
            "Фото и картинки (Wikimedia Commons)", "wikimedia")
        self.search_source_combo.addItem("Видео (RuTube)", "rutube")
        self.search_source_combo.addItem("Видео (VK Видео)", "vkvideo")
        self.search_source_combo.addItem("Видео (Одноклассники OK.ru)", "okru")
        hb_search.addWidget(self.search_source_combo)
        self.btn_search_find = QPushButton(tr("search_btn"))
        self.btn_search_find.clicked.connect(self._search_start)
        hb_search.addWidget(self.btn_search_find)
        vb_search.addLayout(hb_search)
        se_layout.addWidget(self.gb_search)

        self.gb_results = QGroupBox(tr("search_results_group"))
        vb_results = QVBoxLayout(self.gb_results)
        self.search_list = SearchResultListWidget()
        self.search_list.setSelectionMode(QListWidget.ExtendedSelection)
        self.search_list.setAlternatingRowColors(True)
        self.search_list.itemDoubleClicked.connect(
            lambda _item: self._search_download())
        vb_results.addWidget(self.search_list)
        hb_pager = QHBoxLayout()
        self.btn_page_prev = QPushButton("← Назад")
        self.btn_page_prev.setEnabled(False)
        self.btn_page_prev.clicked.connect(self._search_prev_page)
        hb_pager.addWidget(self.btn_page_prev)
        self.page_label = QLabel("Страница —")
        self.page_label.setAlignment(Qt.AlignCenter)
        hb_pager.addWidget(self.page_label, 1)
        self.btn_page_next = QPushButton("Вперёд →")
        self.btn_page_next.setEnabled(False)
        self.btn_page_next.clicked.connect(self._search_next_page)
        hb_pager.addWidget(self.btn_page_next)
        vb_results.addLayout(hb_pager)

        hb_search_actions = QHBoxLayout()
        self.btn_search_download = QPushButton(tr("search_download"))
        self.btn_search_download.clicked.connect(self._search_download)
        hb_search_actions.addWidget(self.btn_search_download)
        self.btn_search_queue = QPushButton(tr("search_queue"))
        self.btn_search_queue.clicked.connect(self._search_add_to_queue)
        hb_search_actions.addWidget(self.btn_search_queue)
        self.btn_search_browser = QPushButton(tr("search_open_browser"))
        self.btn_search_browser.clicked.connect(self._search_open_browser)
        hb_search_actions.addWidget(self.btn_search_browser)
        hb_search_actions.addStretch()
        vb_results.addLayout(hb_search_actions)
        se_layout.addWidget(self.gb_results, 1)
        self.tabs.addTab(se_page, tr("tab_search"))

        # ================= Вкладка «Конвертер и редактор» =================
        cv_page = QWidget()
        cv_layout = QVBoxLayout(cv_page)
        self.gb_conv_files = QGroupBox(tr("conv_files_group"))
        vb_files = QVBoxLayout(self.gb_conv_files)
        self.conv_list = MediaListWidget()
        self.conv_list.setSelectionMode(QListWidget.ExtendedSelection)
        self.conv_list.setAlternatingRowColors(True)
        self.conv_list.filesChanged.connect(self._conv_update_formats)
        vb_files.addWidget(self.conv_list)
        hb_files = QHBoxLayout()
        self.btn_conv_add_files = QPushButton(tr("conv_add_files"))
        self.btn_conv_add_files.clicked.connect(self._conv_add_files)
        hb_files.addWidget(self.btn_conv_add_files)
        self.btn_conv_remove = QPushButton(tr("conv_remove"))
        self.btn_conv_remove.clicked.connect(self._conv_remove_selected)
        hb_files.addWidget(self.btn_conv_remove)
        self.btn_conv_clear = QPushButton(tr("conv_clear_list"))
        self.btn_conv_clear.clicked.connect(self._conv_clear_list)
        hb_files.addWidget(self.btn_conv_clear)
        hb_files.addStretch()
        vb_files.addLayout(hb_files)
        cv_layout.addWidget(self.gb_conv_files, 1)

        self.gb_conv_merge = QGroupBox(tr("conv_merge_check"))
        vb_merge = QVBoxLayout(self.gb_conv_merge)
        self.conv_merge_check = QCheckBox(tr("conv_merge_check"))
        vb_merge.addWidget(self.conv_merge_check)
        hb_merge = QHBoxLayout()
        self.lbl_merge_name = QLabel(tr("conv_merge_name"))
        hb_merge.addWidget(self.lbl_merge_name)
        self.conv_merge_name = QLineEdit()
        self.conv_merge_name.setPlaceholderText("merged")
        hb_merge.addWidget(self.conv_merge_name, 1)
        vb_merge.addLayout(hb_merge)
        self.gb_conv_merge.setVisible(False)
        cv_layout.addWidget(self.gb_conv_merge)

        self.gb_conv_settings = QGroupBox(tr("conv_settings_group"))
        vb_conv = QVBoxLayout(self.gb_conv_settings)
        hb_fmt = QHBoxLayout()
        self.lbl_target_fmt = QLabel(tr("conv_target_fmt"))
        hb_fmt.addWidget(self.lbl_target_fmt)
        self.conv_format_combo = QComboBox()
        self.conv_format_combo.addItem(tr("conv_hint_initial"), None)
        self.conv_format_combo.setEnabled(False)
        hb_fmt.addWidget(self.conv_format_combo, 1)
        vb_fmt_extra = QHBoxLayout()
        vb_fmt_extra.addWidget(QLabel("Сжать видео до (МБ):"))
        self.conv_target_mb = QLineEdit()
        self.conv_target_mb.setPlaceholderText("Авто")
        self.conv_target_mb.setFixedWidth(55)
        vb_fmt_extra.addWidget(self.conv_target_mb)
        vb_fmt_extra.addWidget(QLabel("Водяной знак:"))
        self.conv_watermark = QLineEdit()
        self.conv_watermark.setPlaceholderText("Текст в углу")
        self.conv_watermark.setFixedWidth(130)
        vb_fmt_extra.addWidget(self.conv_watermark)
        hb_fmt.addLayout(vb_fmt_extra)
        vb_conv.addLayout(hb_fmt)

        self.conv_hint = QLabel(tr("conv_hint_initial"))
        self.conv_hint.setWordWrap(True)
        self.conv_hint.setStyleSheet("color: gray;")
        vb_conv.addWidget(self.conv_hint)

        self.conv_trim_check = QCheckBox(tr("conv_trim"))
        self.conv_trim_check.toggled.connect(self._conv_trim_toggled)
        vb_conv.addWidget(self.conv_trim_check)
        hb_trim = QHBoxLayout()
        hb_trim.addWidget(QLabel(tr("conv_trim_start")))
        self.conv_trim_start = QLineEdit()
        self.conv_trim_start.setPlaceholderText("00:00:00 или 00:15")
        self.conv_trim_start.setEnabled(False)
        self.conv_trim_start.setFixedWidth(150)
        hb_trim.addWidget(self.conv_trim_start)
        hb_trim.addWidget(QLabel(tr("conv_trim_end")))
        self.conv_trim_end = QLineEdit()
        self.conv_trim_end.setPlaceholderText("00:01:30")
        self.conv_trim_end.setEnabled(False)
        self.conv_trim_end.setFixedWidth(150)
        hb_trim.addWidget(self.conv_trim_end)
        hb_trim.addStretch()
        self.conv_trim_hint = QLabel(tr("conv_trim_hint"))
        self.conv_trim_hint.setStyleSheet("color: gray;")
        hb_trim.addWidget(self.conv_trim_hint)
        vb_conv.addLayout(hb_trim)

        self.gb_conv_audio = QGroupBox(tr("conv_audio_check"))
        vb_audio = QVBoxLayout(self.gb_conv_audio)
        self.conv_audio_check = QCheckBox(tr("conv_audio_check"))
        vb_audio.addWidget(self.conv_audio_check)
        hb_audio_file = QHBoxLayout()
        self.conv_audio_edit = QLineEdit()
        self.conv_audio_edit.setPlaceholderText("audio.mp3")
        self.conv_audio_edit.setEnabled(False)
        hb_audio_file.addWidget(self.conv_audio_edit, 1)
        self.btn_conv_audio_pick = QPushButton(tr("conv_audio_pick"))
        self.btn_conv_audio_pick.clicked.connect(self._conv_pick_audio_file)
        self.btn_conv_audio_pick.setEnabled(False)
        hb_audio_file.addWidget(self.btn_conv_audio_pick)
        vb_audio.addLayout(hb_audio_file)
        hb_audio_mode = QHBoxLayout()
        self.conv_audio_replace_rb = QRadioButton(tr("conv_audio_replace"))
        self.conv_audio_replace_rb.setChecked(True)
        self.conv_audio_mix_rb = QRadioButton(tr("conv_audio_mix"))
        hb_audio_mode.addWidget(self.conv_audio_replace_rb)
        hb_audio_mode.addWidget(self.conv_audio_mix_rb)
        hb_audio_mode.addStretch()
        vb_audio.addLayout(hb_audio_mode)
        hb_volume = QHBoxLayout()
        hb_volume.addWidget(QLabel(tr("conv_volume")))
        self.conv_volume_slider = QSlider(Qt.Horizontal)
        self.conv_volume_slider.setRange(50, 200)
        self.conv_volume_slider.setValue(100)
        self.conv_volume_slider.setFixedWidth(180)
        hb_volume.addWidget(self.conv_volume_slider)
        self.conv_volume_label = QLabel("100%")
        self.conv_volume_slider.valueChanged.connect(
            lambda v: self.conv_volume_label.setText(f"{v}%"))
        hb_volume.addWidget(self.conv_volume_label)
        hb_volume.addStretch()
        vb_audio.addLayout(hb_volume)
        self.conv_fade_check = QCheckBox(tr("conv_fade"))
        vb_audio.addWidget(self.conv_fade_check)
        self.conv_audio_check.toggled.connect(self._conv_audio_toggled)
        cv_layout.addWidget(self.gb_conv_audio)

        self.conv_same_dir_check = QCheckBox(tr("conv_same_dir"))
        self.conv_same_dir_check.setChecked(self.convert_same_dir)
        self.conv_same_dir_check.toggled.connect(self._conv_toggle_same_dir)
        vb_conv.addWidget(self.conv_same_dir_check)
        hb_cdir = QHBoxLayout()
        hb_cdir.addWidget(QLabel(tr("conv_dir")))
        self.conv_dir_display = QLineEdit(self.convert_dir)
        self.conv_dir_display.setReadOnly(True)
        self.conv_dir_display.setFont(QFont("Consolas"))
        hb_cdir.addWidget(self.conv_dir_display, 1)
        self.btn_conv_dir = QPushButton(tr("conv_pick_dir"))
        self.btn_conv_dir.clicked.connect(self._conv_pick_dir)
        hb_cdir.addWidget(self.btn_conv_dir)
        vb_conv.addLayout(hb_cdir)
        cv_layout.addWidget(self.gb_conv_settings)

        self.gb_conv_run = QGroupBox(tr("conv_run_group"))
        vb_run = QVBoxLayout(self.gb_conv_run)
        self.conv_progress = QProgressBar()
        self.conv_progress.setRange(0, 1000)
        self.conv_progress.setValue(0)
        self.conv_progress.setFormat("Ожидание файлов")
        vb_run.addWidget(self.conv_progress)
        self.conv_status = QLabel("Готов к конвертации")
        self.conv_status.setStyleSheet("color: gray;")
        vb_run.addWidget(self.conv_status)
        hb_run = QHBoxLayout()
        self.btn_conv_start = QPushButton(tr("conv_start"))
        self.btn_conv_start.setEnabled(False)
        self.btn_conv_start.clicked.connect(self._conv_start)
        hb_run.addWidget(self.btn_conv_start)
        self.btn_conv_cancel = QPushButton(tr("conv_cancel"))
        self.btn_conv_cancel.setEnabled(False)
        self.btn_conv_cancel.clicked.connect(self._conv_cancel)
        hb_run.addWidget(self.btn_conv_cancel)
        hb_run.addStretch()
        vb_run.addLayout(hb_run)
        cv_layout.addWidget(self.gb_conv_run)
        self.tabs.addTab(cv_page, tr("tab_converter"))
        self._conv_update_dir_widgets()
        self._conv_audio_toggled(False)

        # ================= Вкладка «Плеер» =================
        pl_page = QWidget()
        pl_layout = QVBoxLayout(pl_page)
        pl_layout.setContentsMargins(6, 6, 6, 6)
        self.player_widget = MediaPlayerWidget(pl_page)
        self.player_widget.set_parent_hint(self)
        self.player_widget.summaryRequested.connect(
            lambda path: self._start_summary(url="", local_path=path))
        pl_layout.addWidget(self.player_widget, 1)
        self.tabs.addTab(pl_page, tr("tab_player"))

        # ================= Вкладка «Любимые авторы» =================
        self._build_favorites_tab()

        # ================= Вкладка «Браузер» =================
        self._build_browser_tab()

    # ---------- вкладка «Любимые авторы» ----------

    def _build_favorites_tab(self):
        fav_page = QWidget()
        fav_layout = QVBoxLayout(fav_page)
        self.gb_fav = QGroupBox(tr("fav_group"))
        vb_fav = QVBoxLayout(self.gb_fav)
        hb_add = QHBoxLayout()
        self.fav_edit = QLineEdit()
        self.fav_edit.setPlaceholderText(tr("fav_placeholder"))
        hb_add.addWidget(self.fav_edit, 1)
        self.btn_fav_add = QPushButton(tr("fav_add"))
        self.btn_fav_add.clicked.connect(self._fav_add)
        hb_add.addWidget(self.btn_fav_add)
        self.btn_fav_remove = QPushButton(tr("fav_remove"))
        self.btn_fav_remove.clicked.connect(self._fav_remove)
        hb_add.addWidget(self.btn_fav_remove)
        vb_fav.addLayout(hb_add)

        self.fav_auto_dl_check = QCheckBox(
            "Автоматически скачивать новые ролики авторов (проверка каждый час)")
        vb_fav.addWidget(self.fav_auto_dl_check)

        self.fav_list = QListWidget()
        self.fav_list.setAlternatingRowColors(True)
        self._refresh_fav_list()
        vb_fav.addWidget(self.fav_list, 1)
        fav_layout.addWidget(self.gb_fav, 1)

        self.gb_feed = QGroupBox(tr("fav_feed_group"))
        vb_feed = QVBoxLayout(self.gb_feed)
        hb_feed_ctl = QHBoxLayout()
        hb_feed_ctl.addWidget(QLabel("Автор:"))
        self.fav_target_combo = QComboBox()
        self.fav_target_combo.addItem(tr("fav_all"), "")
        for a in self.favorite_authors:
            self.fav_target_combo.addItem(a["title"], a["url"])
        hb_feed_ctl.addWidget(self.fav_target_combo, 1)
        self.btn_fav_refresh = QPushButton(tr("fav_refresh"))
        self.btn_fav_refresh.clicked.connect(self._fav_refresh)
        hb_feed_ctl.addWidget(self.btn_fav_refresh)
        self.btn_fav_download = QPushButton(tr("fav_download"))
        self.btn_fav_download.setEnabled(False)
        self.btn_fav_download.clicked.connect(self._fav_download_selected)
        hb_feed_ctl.addWidget(self.btn_fav_download)
        vb_feed.addLayout(hb_feed_ctl)
        self.feed_list = QListWidget()
        self.feed_list.setAlternatingRowColors(True)
        self.feed_list.itemDoubleClicked.connect(
            lambda _it: self._fav_download_selected())
        vb_feed.addWidget(self.feed_list, 1)
        fav_layout.addWidget(self.gb_feed, 2)
        self.tabs.addTab(fav_page, tr("tab_favorites"))

    def _refresh_fav_list(self):
        self.fav_list.clear()
        for a in self.favorite_authors:
            item = QListWidgetItem(f"[{author_host_label(a['url'])}] "
                                   f"{a['title']}")
            item.setData(Qt.UserRole, a)
            item.setToolTip(a["url"])
            self.fav_list.addItem(item)

    def _fav_add(self):
        url = normalize_author_url(self.fav_edit.text())
        if not url:
            return
        for a in self.favorite_authors:
            if a["url"] == url:
                QMessageBox.information(self, tr("tab_favorites"),
                                        "Этот автор уже добавлен.")
                return
        self.btn_fav_add.setEnabled(False)
        self.fav_edit.setEnabled(False)
        self._log(f"Проверяю автора: {url}...", "DL")
        self.author_probe_thread = AuthorProbeThread(
            url, self.browser_combo.currentText(), self.cookies_file, self)
        self.author_probe_thread.probeDone.connect(self._fav_add_finished)
        self.author_probe_thread.finished.connect(
            self.author_probe_thread.deleteLater)
        self.author_probe_thread.start()

    def _fav_add_finished(self, url, title):
        self.btn_fav_add.setEnabled(True)
        self.fav_edit.setEnabled(True)
        self.author_probe_thread = None
        for a in self.favorite_authors:
            if a["url"] == url:
                return
        self.favorite_authors.append({"title": title, "url": url})
        save_favorite_authors(self.settings, self.favorite_authors)
        self.fav_edit.clear()
        self._refresh_fav_list()
        self.fav_target_combo.addItem(title, url)
        self._log(f"Добавлен автор: {title} ({url})", "DL")

    def _fav_remove(self):
        item = self.fav_list.currentItem()
        if item is None:
            return
        data = item.data(Qt.UserRole)
        self.favorite_authors = [a for a in self.favorite_authors
                                 if a["url"] != data.get("url")]
        save_favorite_authors(self.settings, self.favorite_authors)
        self._refresh_fav_list()
        idx = self.fav_target_combo.findData(data.get("url"))
        if idx >= 0:
            self.fav_target_combo.removeItem(idx)
        self._log(f"Удалён автор: {data.get('title')}", "WARN")

    def _fav_auto_check_tick(self):
        if not getattr(self, "fav_auto_dl_check", None) or not self.fav_auto_dl_check.isChecked():
            return
        if not self.favorite_authors or self.active_worker is not None:
            return
        self._log("Автопроверка новинок любимых авторов...", "DL")
        self._fav_auto_mode = True
        self._fav_refresh()

    def _fav_refresh(self):
        try:
            if self.author_feed_thread is not None and self.author_feed_thread.isRunning():
                return
        except RuntimeError:
            self.author_feed_thread = None
        target = self.fav_target_combo.currentData() or ""
        self.feed_list.clear()
        self.btn_fav_refresh.setEnabled(False)
        self.btn_fav_download.setEnabled(False)
        self._log("Обновляю ленту любимых авторов...", "DL")
        self.author_feed_thread = AuthorFeedThread(
            self.favorite_authors, target_url=target,
            browser=self.browser_combo.currentText(),
            cookies_file=self.cookies_file)
        self.author_feed_thread.logLine.connect(self._log)
        self.author_feed_thread.itemFound.connect(self._fav_item_found)
        self.author_feed_thread.finishedAll.connect(self._fav_finished)
        self.author_feed_thread.finished.connect(
            self.author_feed_thread.deleteLater)
        self.author_feed_thread.start()

    def _fav_item_found(self, item):
        dur = _format_duration(item.get("duration"))
        text = f"[{item.get('author_title', '')}] {item['title']}"
        if dur:
            text += f"  [{dur}]"
        li = QListWidgetItem(text)
        li.setData(Qt.UserRole, item)
        li.setToolTip(item.get("url", ""))
        self.feed_list.addItem(li)

        if getattr(self, "_fav_auto_mode", False):
            url = normalize_url(item.get("url", ""))
            hist_urls = {h.get("url", "") for h in self._history_entries()}
            if url and url not in hist_urls:
                existing = [l.strip() for l in self.url_edit.toPlainText().splitlines() if l.strip()]
                if url not in existing:
                    existing.append(url)
                    self.url_edit.setPlainText("\n".join(existing))
                    self._log(f"Новый ролик автора добавлен в очередь: {item['title']}", "DL")

    def _fav_finished(self, ok, message):
        self.author_feed_thread = None
        self.btn_fav_refresh.setEnabled(True)
        self.btn_fav_download.setEnabled(self.feed_list.count() > 0)
        self._log(f"Лента авторов: {message}", "DL" if ok else "WARN")
        if getattr(self, "_fav_auto_mode", False):
            self._fav_auto_mode = False
            if self.url_edit.toPlainText().strip() and self.active_worker is None:
                self._start_download()

    def _fav_download_selected(self):
        item = self.feed_list.currentItem()
        if item is None:
            return
        data = item.data(Qt.UserRole)
        url = data.get("url", "")
        if not url:
            return
        self.url_edit.setPlainText(normalize_url(url))
        self.tabs.setCurrentIndex(0)
        self._start_download()

    # ---------- вкладка «Браузер» ----------

    def _build_browser_tab(self):
        br_page = QWidget()
        br_layout = QVBoxLayout(br_page)
        if not HAS_WEBENGINE:
            self.browser_view = None
            warn = QLabel(tr("browser_unavailable"))
            warn.setWordWrap(True)
            warn.setAlignment(Qt.AlignCenter)
            warn.setStyleSheet("color: #c00000; font-weight: bold;")
            br_layout.addWidget(warn, 1)
            self.tabs.addTab(br_page, tr("tab_browser"))
            return
        hb_addr = QHBoxLayout()
        self.btn_br_back = QPushButton(tr("browser_back"))
        self.btn_br_back.clicked.connect(lambda: self.browser_view.back())
        hb_addr.addWidget(self.btn_br_back)
        self.btn_br_forward = QPushButton(tr("browser_forward"))
        self.btn_br_forward.clicked.connect(lambda: self.browser_view.forward())
        hb_addr.addWidget(self.btn_br_forward)
        self.btn_br_reload = QPushButton(tr("browser_reload"))
        self.btn_br_reload.clicked.connect(lambda: self.browser_view.reload())
        hb_addr.addWidget(self.btn_br_reload)
        self.btn_br_home = QPushButton(tr("browser_home"))
        self.btn_br_home.clicked.connect(self._browser_go_home)
        hb_addr.addWidget(self.btn_br_home)
        self.browser_addr = QLineEdit()
        self.browser_addr.setPlaceholderText(tr("browser_addr"))
        self.browser_addr.returnPressed.connect(self._browser_navigate)
        hb_addr.addWidget(self.browser_addr, 1)
        self.btn_br_go = QPushButton(tr("browser_go"))
        self.btn_br_go.clicked.connect(self._browser_navigate)
        hb_addr.addWidget(self.btn_br_go)
        self.btn_br_download = QPushButton(tr("browser_download_page"))
        self.btn_br_download.clicked.connect(self._browser_download_current)
        hb_addr.addWidget(self.btn_br_download)
        br_layout.addLayout(hb_addr)

        self._br_layout = br_layout
        self.browser_view = None
        self.tabs.addTab(br_page, tr("tab_browser"))
        self._browser_loaded = False

    def _browser_go_home(self):
        if self.browser_view is not None:
            self._browser_loaded = False

    def _browser_navigate(self):
        if self.browser_view is None:
            return
        raw = self.browser_addr.text().strip()
        if not raw:
            return
        if not re.match(r"^https?://", raw, re.I) and \
                "." not in raw and " " not in raw:
            url = "https://duckduckgo.com" + quote(raw)
        else:
            url = normalize_url(raw)
        self.browser_view.setUrl(QUrl(url))

    def _browser_url_changed(self, qurl):
        if getattr(self, "browser_addr", None) is not None:
            self.browser_addr.setText(qurl.toString())

    def _browser_load_finished(self, ok):
        try:
            self.btn_br_back.setEnabled(
                self.browser_view.history().canGoBack())
            self.btn_br_forward.setEnabled(
                self.browser_view.history().canGoForward())
        except Exception:
            pass

    def _browser_download_current(self):
        if self.browser_view is None:
            return
        url = self.browser_view.url().toString()
        if not url:
            return
        self._log(f"Из браузера в загрузчик: {url}", "DL")
        self.url_edit.setPlainText(normalize_url(url))
        self.tabs.setCurrentIndex(0)
        if self.active_worker is None:
            self._start_download()

    def _browser_download_requested(self, download):
        try:
            url = download.url().toString()
        except Exception:
            url = ""
        if not url:
            try:
                download.cancel()
            except Exception:
                pass
            return
        try:
            download.cancel()
        except Exception:
            pass
        self._log(f"Браузер предложил скачать: {url}", "DL")
        self.url_edit.setPlainText(normalize_url(url))
        self.tabs.setCurrentIndex(0)
        if self.active_worker is None:
            self._start_download()

    # ---------- меню ----------

    def _setup_menu(self):
        self.menu_file = self.menuBar().addMenu(tr("menu_file"))
        self.act_hist = QAction(tr("menu_history"), self)
        self.act_hist.triggered.connect(self._show_history)
        self.act_search = QAction(tr("menu_search"), self)
        self.act_search.triggered.connect(lambda: self.tabs.setCurrentIndex(1))
        self.act_converter = QAction(tr("menu_converter"), self)
        self.act_converter.triggered.connect(
            lambda: self.tabs.setCurrentIndex(2))
        self.act_player = QAction(tr("menu_player"), self)
        self.act_player.triggered.connect(lambda: self.tabs.setCurrentIndex(3))
        self.act_favorites = QAction(tr("menu_favorites"), self)
        self.act_favorites.triggered.connect(
            lambda: self.tabs.setCurrentIndex(4))
        self.act_browser = QAction(tr("menu_browser"), self)
        self.act_browser.triggered.connect(
            lambda: self.tabs.setCurrentIndex(5))
        self.act_sort_now = QAction(tr("menu_sort_now"), self)
        self.act_sort_now.triggered.connect(self.sort_folder_now)
        self.act_load_txt = QAction(tr("menu_load_txt"), self)
        self.act_load_txt.triggered.connect(self._load_urls_from_file)
        self.act_clear_logs = QAction(tr("menu_clear_logs"), self)
        self.act_clear_logs.triggered.connect(self.clear_logs)
        self.act_quit = QAction(tr("menu_quit"), self)
        self.act_quit.triggered.connect(self._force_quit)

        self.menu_file.addAction(self.act_hist)
        self.menu_file.addAction(self.act_search)
        self.menu_file.addAction(self.act_converter)
        self.menu_file.addAction(self.act_player)
        self.menu_file.addAction(self.act_favorites)
        self.menu_file.addAction(self.act_browser)
        self.menu_file.addAction(self.act_sort_now)
        self.menu_file.addAction(self.act_load_txt)
        self.menu_file.addAction(self.act_clear_logs)
        self.menu_file.addSeparator()
        self.menu_file.addAction(self.act_quit)

        self.menu_view = self.menuBar().addMenu(tr("menu_view"))
        self.act_dark = QAction(tr("menu_dark"), self, checkable=True)
        self.act_dark.setChecked(self.dark_theme)
        self.act_dark.toggled.connect(self._toggle_dark)
        self.menu_view.addAction(self.act_dark)
        self.menu_view.addSeparator()
        self.act_accent = QAction(tr("menu_accent"), self)
        self.act_accent.triggered.connect(self.choose_accent)
        self.menu_view.addAction(self.act_accent)
        self.act_bg = QAction(tr("menu_bg"), self)
        self.act_bg.triggered.connect(self.choose_bg_color)
        self.menu_view.addAction(self.act_bg)
        self.act_text_color = QAction(tr("menu_text_color"), self)
        self.act_text_color.triggered.connect(self.choose_text_color)
        self.menu_view.addAction(self.act_text_color)
        self.act_reset_colors = QAction(tr("menu_reset_colors"), self)
        self.act_reset_colors.triggered.connect(self.reset_custom_colors)
        self.menu_view.addAction(self.act_reset_colors)

        # Праздничные темы и частицы с коллизиями
        self.menu_view.addSeparator()
        self.holiday_menu = self.menu_view.addMenu("Праздничная тема оформления")
        self.holiday_actions = {}
        for h_key, h_data in HOLIDAY_THEMES.items():
            act = QAction(h_data["name"], self, checkable=True)
            act.setChecked(h_key == self.holiday_theme)
            act.triggered.connect(lambda _=False, k=h_key: self._set_holiday_theme(k))
            self.holiday_menu.addAction(act)
            self.holiday_actions[h_key] = act

        self.particles_menu = self.menu_view.addMenu("Погода и частицы (поверх окна)")
        self.particle_actions = {}
        for p_key, p_label in PARTICLE_EFFECTS.items():
            act = QAction(p_label, self, checkable=True)
            act.setChecked(p_key == self.particle_effect)
            act.triggered.connect(lambda _=False, k=p_key: self._set_particle_effect(k))
            self.particles_menu.addAction(act)
            self.particle_actions[p_key] = act

        self.particles_menu.addSeparator()
        for dens_label, dens_val in (("Мало частиц (лёгкий фон)", 25),
                                     ("Средне (оптимально)", 45),
                                     ("Много (метель / ливень)", 95)):
            act_d = QAction(dens_label, self)
            act_d.triggered.connect(lambda _=False, v=dens_val: self._set_particle_density(v))
            self.particles_menu.addAction(act_d)

        self.particles_menu.addSeparator()
        self.act_particle_physics = QAction(
            "Физика и коллизии (оседать на кнопки + сдувать мышкой)",
            self, checkable=True)
        self.act_particle_physics.setChecked(self.particle_physics)
        self.act_particle_physics.toggled.connect(self._toggle_particle_physics)
        self.particles_menu.addAction(self.act_particle_physics)

        self.act_clear_snow = QAction(
            "Убрать осевший снег и листья с кнопок", self)
        self.act_clear_snow.triggered.connect(
            lambda: self.overlay.clear_settled()
            if getattr(self, "overlay", None) is not None else None)
        self.particles_menu.addAction(self.act_clear_snow)

        self.menu_extra = self.menuBar().addMenu("Доп. функции")
        self.menu_extra.addAction(self.act_search)
        self.menu_extra.addAction(self.act_converter)
        self.menu_extra.addAction(self.act_player)
        self.menu_extra.addAction(self.act_favorites)
        self.menu_extra.addAction(self.act_browser)
        self.menu_extra.addSeparator()
        self.menu_extra.addAction(self.act_sort_now)

        self.menu_ai = self.menuBar().addMenu(tr("menu_ai"))
        self.act_ask_summary = QAction(tr("menu_ask_summary"), self,
                                       checkable=True)
        self.act_ask_summary.setChecked(self.ask_summary)
        self.act_ask_summary.toggled.connect(self._toggle_ask_summary)
        self.menu_ai.addAction(self.act_ask_summary)
        self.act_sum_now = QAction(tr("menu_summarize_url"), self)
        self.act_sum_now.triggered.connect(self._summarize_from_field)
        self.menu_ai.addAction(self.act_sum_now)
        self.act_sum_local = QAction(tr("menu_summarize_local"), self)
        self.act_sum_local.triggered.connect(self._summarize_local_file)
        self.menu_ai.addAction(self.act_sum_local)
        self.menu_ai.addSeparator()
        self.act_ai_models = QAction(
            "Выбор и загрузка локальной ИИ-модели (Gemma, Qwen, DeepSeek)...", self)
        self.act_ai_models.triggered.connect(self._open_ai_model_manager)
        self.menu_ai.addAction(self.act_ai_models)

        self.menu_settings = self.menuBar().addMenu(tr("menu_settings"))
        self.act_auto_sort = QAction(tr("menu_auto_sort"), self,
                                     checkable=True)
        self.act_auto_sort.setChecked(self.auto_sort)
        self.act_auto_sort.toggled.connect(self.toggle_auto_sort)
        self.menu_settings.addAction(self.act_auto_sort)

        self.sort_sub_menu = self.menu_settings.addMenu("Режим автосортировки")
        self.sort_sub_actions = {}
        for skey, slabel in SORT_SUBMODES.items():
            act = QAction(slabel, self, checkable=True)
            act.setChecked(skey == self.sort_submode)
            act.triggered.connect(lambda _=False, k=skey: self._set_sort_submode(k))
            self.sort_sub_menu.addAction(act)
            self.sort_sub_actions[skey] = act

        self.conflict_menu = self.menu_settings.addMenu(
            "При совпадении имён файлов")
        self.conflict_actions = {}
        for mode_key, mode_label in CONFLICT_MODES.items():
            act = QAction(mode_label, self, checkable=True)
            act.setChecked(mode_key == self.conflict_mode)
            act.triggered.connect(
                lambda _=False, k=mode_key: self._set_conflict_mode(k))
            self.conflict_menu.addAction(act)
            self.conflict_actions[mode_key] = act

        self.act_clip = QAction(tr("menu_clip_watch"), self, checkable=True)
        self.act_clip.setChecked(self.watch_clipboard)
        self.act_clip.toggled.connect(self._toggle_clipboard_watch)
        self.menu_settings.addAction(self.act_clip)

        self.menu_settings.addSeparator()
        self.act_net_settings = QAction(
            "Сеть: Прокси и подключение туннеля по ссылке...", self)
        self.act_net_settings.triggered.connect(self._open_network_settings)
        self.menu_settings.addAction(self.act_net_settings)

        self.menu_settings.addSeparator()
        self.lang_menu = self.menu_settings.addMenu(tr("menu_language"))
        self._build_language_menu()
        self.menu_settings.addSeparator()
        self.act_auto_update = QAction(
            "Автоматически проверять обновления компонентов", self, checkable=True)
        self.act_auto_update.setChecked(self.auto_update_components)
        self.act_auto_update.toggled.connect(self._toggle_auto_update)
        self.menu_settings.addAction(self.act_auto_update)
        act_upd_now = QAction("Обновить компоненты (yt-dlp)...", self)
        act_upd_now.triggered.connect(self._update_components_now)
        self.menu_settings.addAction(act_upd_now)
        if self.auto_update_components:
            last_upd = float(self.settings.value("last_ytdlp_check_ts", 0) or 0)
            if time.time() - last_upd > 86400 or not find_ytdlp_binary():
                QTimer.singleShot(1500, self._check_components_auto)

        self.menu_help = self.menuBar().addMenu(tr("menu_help"))
        self.act_about = QAction(tr("menu_about"), self)
        self.act_about.triggered.connect(self._show_about)
        self.menu_help.addAction(self.act_about)

    def _open_ai_model_manager(self):
        AIModelManagerDialog(self.settings, self).exec()

    def _open_network_settings(self):
        NetworkSettingsDialog(self.settings, self.net_manager, self).exec()

    def _set_sort_submode(self, key):
        self.sort_submode = key
        self._save_settings()
        for k, act in self.sort_sub_actions.items():
            act.setChecked(k == key)

    def _set_conflict_mode(self, mode_key):
        self.conflict_mode = mode_key
        self._save_settings()
        for k, act in self.conflict_actions.items():
            act.setChecked(k == mode_key)

    def _set_holiday_theme(self, key):
        self.holiday_theme = key
        self.settings.setValue("holiday_theme", key)
        for k, act in self.holiday_actions.items():
            act.setChecked(k == key)
        target_p = HOLIDAY_THEMES[key].get("particles") or "none"
        self._set_particle_effect(target_p)
        self._apply_theme()

    def _set_particle_effect(self, key):
        self.particle_effect = key
        self.settings.setValue("particle_effect", key)
        for k, act in self.particle_actions.items():
            act.setChecked(k == key)
        if getattr(self, "overlay", None) is not None:
            self.overlay.set_effect(key, self.particle_density)

    def _set_particle_density(self, val):
        self.particle_density = val
        self.settings.setValue("particle_density", val)
        if getattr(self, "overlay", None) is not None:
            self.overlay.set_density(val)

    def _toggle_particle_physics(self, checked):
        self.particle_physics = bool(checked)
        self.settings.setValue("particle_physics", self.particle_physics)
        if getattr(self, "overlay", None) is not None:
            self.overlay.set_physics_enabled(self.particle_physics)

    def _build_language_menu(self):
        self.lang_menu.clear()
        self.lang_actions = {}
        for code, name in LANGUAGE_NAMES.items():
            act = QAction(name, self, checkable=True)
            act.setChecked(code == CURRENT_LANG)
            act.triggered.connect(
                lambda _=False, c=code: self._change_language(c))
            self.lang_menu.addAction(act)
            self.lang_actions[code] = act

    def _change_language(self, code):
        if code not in TRANSLATIONS:
            return
        set_language(code)
        self.settings.setValue("language", code)
        for c, act in self.lang_actions.items():
            act.setChecked(c == code)
        self._retranslate_ui()

    def _retranslate_ui(self):
        self.setWindowTitle(tr("app_title"))
        self.menu_file.setTitle(tr("menu_file"))
        self.act_hist.setText(tr("menu_history"))
        self.act_search.setText(tr("menu_search"))
        self.act_converter.setText(tr("menu_converter"))
        self.act_player.setText(tr("menu_player"))
        self.act_favorites.setText(tr("menu_favorites"))
        self.act_browser.setText(tr("menu_browser"))
        self.act_sort_now.setText(tr("menu_sort_now"))
        self.act_load_txt.setText(tr("menu_load_txt"))
        self.act_clear_logs.setText(tr("menu_clear_logs"))
        self.act_quit.setText(tr("menu_quit"))
        self.menu_view.setTitle(tr("menu_view"))
        self.act_dark.setText(tr("menu_dark"))
        self.act_accent.setText(tr("menu_accent"))
        self.act_bg.setText(tr("menu_bg"))
        self.act_text_color.setText(tr("menu_text_color"))
        self.act_reset_colors.setText(tr("menu_reset_colors"))
        self.menu_ai.setTitle(tr("menu_ai"))
        self.act_ask_summary.setText(tr("menu_ask_summary"))
        self.act_sum_now.setText(tr("menu_summarize_url"))
        self.act_sum_local.setText(tr("menu_summarize_local"))
        self.menu_settings.setTitle(tr("menu_settings"))
        self.act_auto_sort.setText(tr("menu_auto_sort"))
        self.act_clip.setText(tr("menu_clip_watch"))
        self.lang_menu.setTitle(tr("menu_language"))
        self.menu_help.setTitle(tr("menu_help"))
        self.act_about.setText(tr("menu_about"))
        self.tabs.setTabText(0, tr("tab_downloader"))
        self.tabs.setTabText(1, tr("tab_search"))
        self.tabs.setTabText(2, tr("tab_converter"))
        self.tabs.setTabText(3, tr("tab_player"))
        self.tabs.setTabText(4, tr("tab_favorites"))
        self.tabs.setTabText(5, tr("tab_browser"))
        self.gb_logs.setTitle(tr("lbl_logs_group"))
        self.btn_clear_logs.setText(tr("btn_clear_logs"))
        self.gb_url.setTitle(tr("lbl_urls_group"))
        self.url_edit.setPlaceholderText(tr("lbl_url_placeholder"))
        self.btn_load_txt.setText(tr("btn_load_txt"))
        self.btn_paste_clip.setText(tr("btn_paste_clip"))
        self.btn_clear_urls.setText(tr("btn_clear"))
        self.playlist_check.setText(tr("chk_playlist"))
        self.gb_auth.setTitle(tr("lbl_auth_group"))
        self.lbl_cookies.setText(tr("lbl_cookies"))
        self.btn_cookie_file.setText(tr("btn_pick_cookie"))
        self.lbl_auth_hint.setText(tr("lbl_auth_hint"))
        self.gb_path.setTitle(tr("lbl_path_group"))
        self.btn_browse.setText(tr("btn_change_path"))
        self.btn_open_dir.setText(tr("btn_open_folder"))
        self.btn_sort.setText(tr("btn_sort_folder"))
        self.btn_history.setText(tr("btn_history"))
        self.btn_cancel.setText(tr("btn_cancel"))
        self.btn_start.setText(tr("btn_start"))
        if self.active_worker is None:
            self.status_label.setText(tr("status_ready"))
            self.progress.setFormat(tr("status_ready"))
        self.gb_search.setTitle(tr("search_group"))
        self.search_edit.setPlaceholderText(tr("search_placeholder"))
        self.btn_search_find.setText(tr("search_btn"))
        self.gb_results.setTitle(tr("search_results_group"))
        self.btn_search_download.setText(tr("search_download"))
        self.btn_search_queue.setText(tr("search_queue"))
        self.btn_search_browser.setText(tr("search_open_browser"))
        self.gb_conv_files.setTitle(tr("conv_files_group"))
        self.btn_conv_add_files.setText(tr("conv_add_files"))
        self.btn_conv_remove.setText(tr("conv_remove"))
        self.btn_conv_clear.setText(tr("conv_clear_list"))
        self.gb_conv_settings.setTitle(tr("conv_settings_group"))
        self.lbl_target_fmt.setText(tr("conv_target_fmt"))
        self.conv_hint.setText(tr("conv_hint_initial"))
        self.conv_trim_check.setText(tr("conv_trim"))
        self.conv_trim_hint.setText(tr("conv_trim_hint"))
        self.conv_same_dir_check.setText(tr("conv_same_dir"))
        self.gb_conv_run.setTitle(tr("conv_run_group"))
        self.btn_conv_start.setText(tr("conv_start"))
        self.btn_conv_cancel.setText(tr("conv_cancel"))
        self.gb_conv_merge.setTitle(tr("conv_merge_check"))
        self.conv_merge_check.setText(tr("conv_merge_check"))
        self.lbl_merge_name.setText(tr("conv_merge_name"))
        self.gb_conv_audio.setTitle(tr("conv_audio_check"))
        self.conv_audio_check.setText(tr("conv_audio_check"))
        self.btn_conv_audio_pick.setText(tr("conv_audio_pick"))
        self.conv_audio_replace_rb.setText(tr("conv_audio_replace"))
        self.conv_audio_mix_rb.setText(tr("conv_audio_mix"))
        self.conv_fade_check.setText(tr("conv_fade"))
        self.gb_fav.setTitle(tr("fav_group"))
        self.fav_edit.setPlaceholderText(tr("fav_placeholder"))
        self.btn_fav_add.setText(tr("fav_add"))
        self.btn_fav_remove.setText(tr("fav_remove"))
        self.gb_feed.setTitle(tr("fav_feed_group"))
        self.btn_fav_refresh.setText(tr("fav_refresh"))
        self.btn_fav_download.setText(tr("fav_download"))
        if HAS_WEBENGINE and self.browser_view is not None:
            self.btn_br_back.setText(tr("browser_back"))
            self.btn_br_forward.setText(tr("browser_forward"))
            self.btn_br_reload.setText(tr("browser_reload"))
            self.btn_br_home.setText(tr("browser_home"))
            self.browser_addr.setPlaceholderText(tr("browser_addr"))
            self.btn_br_go.setText(tr("browser_go"))
            self.btn_br_download.setText(tr("browser_download_page"))
        if self.player_widget is not None:
            self.player_widget.retranslate()

    def _show_about(self):
        AboutDialog(self.settings, self).exec()

    # ---------- трей и горячие клавиши ----------

    def _setup_tray(self):
        self.tray = QSystemTrayIcon(make_app_icon(self.accent_color), self)
        self.tray.setToolTip(tr("app_title"))
        self.tray_menu = QMenu()
        self.act_tray_show = QAction("Показать окно", self)
        self.act_tray_show.triggered.connect(self.showNormal)
        self.act_tray_hist = QAction(tr("menu_history"), self)
        self.act_tray_hist.triggered.connect(self._show_history)
        self.act_tray_search = QAction(tr("menu_search"), self)
        self.act_tray_search.triggered.connect(
            lambda: self.tabs.setCurrentIndex(1))
        self.act_tray_conv = QAction(tr("menu_converter"), self)
        self.act_tray_conv.triggered.connect(
            lambda: self.tabs.setCurrentIndex(2))
        self.act_tray_player = QAction(tr("menu_player"), self)
        self.act_tray_player.triggered.connect(
            lambda: self.tabs.setCurrentIndex(3))
        self.act_tray_quit = QAction(tr("menu_quit"), self)
        self.act_tray_quit.triggered.connect(self._force_quit)
        self.tray_menu.addAction(self.act_tray_show)
        self.tray_menu.addAction(self.act_tray_hist)
        self.tray_menu.addAction(self.act_tray_search)
        self.tray_menu.addAction(self.act_tray_conv)
        self.tray_menu.addAction(self.act_tray_player)
        self.tray_menu.addSeparator()
        self.tray_menu.addAction(self.act_tray_quit)
        self.tray.setContextMenu(self.tray_menu)
        self.tray.activated.connect(
            lambda reason: self.showNormal()
            if reason == QSystemTrayIcon.Trigger else None)
        self.tray.show()

    def _setup_shortcuts(self):
        QShortcut(QKeySequence("Ctrl+Enter"), self, self._start_download)
        QShortcut(QKeySequence("Ctrl+F"), self, self._focus_search)
        QShortcut(QKeySequence("Ctrl+L"), self, self.clear_logs)
        QShortcut(QKeySequence("Esc"), self, self._cancel_current_task)
        QShortcut(QKeySequence("Ctrl+P"), self,
                  lambda: self.tabs.setCurrentIndex(3))
        QShortcut(QKeySequence("Space"), self, self._player_toggle_play)

    def _player_toggle_play(self):
        if self.tabs.currentIndex() != 3 or self.player_widget is None:
            return
        w = QApplication.focusWidget()
        if isinstance(w, (QLineEdit, QTextEdit)):
            return
        self.player_widget._toggle_play()

    def _focus_search(self):
        self.tabs.setCurrentIndex(1)
        self.search_edit.setFocus()
        self.search_edit.selectAll()

    # ---------- тема и палитра ----------

    def get_colors(self):
        if getattr(self, "holiday_theme", "none") in HOLIDAY_THEMES and self.holiday_theme != "none":
            ht = HOLIDAY_THEMES[self.holiday_theme]
            c = {
                "bg": ht["bg"],
                "secondary_bg": ht["secondary_bg"],
                "text": ht["text"],
                "muted": ht["muted"],
                "border": ht["border"],
                "accent": ht["accent"],
            }
        else:
            c = dict(DARK_THEME_COLORS if self.dark_theme else LIGHT_THEME_COLORS)
            c["accent"] = self.accent_color
        if self.custom_bg:
            base = QColor(self.custom_bg)
            if base.lightness() <= 128:
                c["secondary_bg"] = base.lighter(115).name()
                c["border"] = base.lighter(170).name()
            else:
                c["secondary_bg"] = base.darker(106).name()
                c["border"] = base.darker(118).name()
            c["bg"] = self.custom_bg
        if self.custom_text:
            c["text"] = self.custom_text
            muted = QColor(self.custom_text)
            muted.setAlpha(160)
            c["muted"] = muted.name(QColor.HexArgb)
        return c

    def _toggle_dark(self, checked):
        self.dark_theme = checked
        if self.holiday_theme != "none":
            self._set_holiday_theme("none")
        self._save_settings()
        self._apply_theme()

    def choose_accent(self):
        color = QColorDialog.getColor(QColor(self.accent_color), self,
                                      "Цвет акцента")
        if color.isValid():
            self.accent_color = color.name()
            self._save_settings()
            self._apply_theme()
            icon = make_app_icon(self.accent_color)
            self.setWindowIcon(icon)
            self.tray.setIcon(icon)

    def choose_bg_color(self):
        start = QColor(self.custom_bg) if self.custom_bg else QColor(
            DARK_THEME_COLORS["bg"] if self.dark_theme
            else LIGHT_THEME_COLORS["bg"])
        color = QColorDialog.getColor(start, self, "Цвет фона")
        if color.isValid():
            self.custom_bg = color.name()
            self._save_settings()
            self._apply_theme()

    def choose_text_color(self):
        start = QColor(self.custom_text) if self.custom_text else QColor(
            DARK_THEME_COLORS["text"] if self.dark_theme
            else LIGHT_THEME_COLORS["text"])
        color = QColorDialog.getColor(start, self, "Цвет текста")
        if color.isValid():
            self.custom_text = color.name()
            self._save_settings()
            self._apply_theme()

    def reset_custom_colors(self):
        self.custom_bg = ""
        self.custom_text = ""
        self.accent_color = "#3fa63f"
        self.holiday_theme = "none"
        self.settings.setValue("holiday_theme", "none")
        self._save_settings()
        self._apply_theme()
        icon = make_app_icon(self.accent_color)
        self.setWindowIcon(icon)
        self.tray.setIcon(icon)

    def _apply_theme(self):
        c = self.get_colors()
        active_accent = c.get("accent", self.accent_color)
        app = QApplication.instance()
        pal = QPalette()
        pal.setColor(QPalette.Window, QColor(c["bg"]))
        pal.setColor(QPalette.WindowText, QColor(c["text"]))
        pal.setColor(QPalette.Base, QColor(c["secondary_bg"]))
        pal.setColor(QPalette.AlternateBase, QColor(c["bg"]))
        pal.setColor(QPalette.Text, QColor(c["text"]))
        pal.setColor(QPalette.Button, QColor(c["secondary_bg"]))
        pal.setColor(QPalette.ButtonText, QColor(c["text"]))
        pal.setColor(QPalette.ToolTipBase, QColor(c["secondary_bg"]))
        pal.setColor(QPalette.ToolTipText, QColor(c["text"]))
        pal.setColor(QPalette.PlaceholderText, QColor(c["muted"]))
        pal.setColor(QPalette.Highlight, QColor(active_accent))
        pal.setColor(QPalette.HighlightedText, QColor("#ffffff"))
        pal.setColor(QPalette.Disabled, QPalette.Text, QColor(c["muted"]))
        pal.setColor(QPalette.Disabled, QPalette.ButtonText,
                     QColor(c["muted"]))
        app.setPalette(pal)
        self.setStyleSheet(f"""
            QMainWindow, QDialog {{ background: {c['bg']}; }}
            QWidget {{ color: {c['text']}; }}
            QLineEdit, QTextEdit, QComboBox, QListWidget, QTimeEdit {{
                background: {c['secondary_bg']};
                color: {c['text']};
                border: 1px solid {c['border']};
                border-radius: 5px;
                padding: 4px 6px;
            }}
            QPushButton {{
                background: {c['secondary_bg']};
                color: {c['text']};
                border: 1px solid {c['border']};
                border-radius: 5px;
                padding: 5px 12px;
            }}
            QPushButton:hover {{ border-color: {active_accent}; }}
            QPushButton:disabled {{ color: {c['muted']}; }}
            QProgressBar {{
                border: 1px solid {c['border']};
                border-radius: 4px;
                background: {c['secondary_bg']};
                color: {c['text']};
                text-align: center;
                height: 24px;
            }}
            QProgressBar::chunk {{
                background-color: {active_accent};
                border-radius: 3px;
            }}
            QGroupBox {{
                border: 1px solid {c['border']};
                border-radius: 6px;
                margin-top: 10px;
                padding-top: 6px;
            }}
            QGroupBox::title {{
                subcontrol-origin: margin;
                left: 10px;
                padding: 0 4px;
            }}
            QTabWidget::pane {{
                border: 1px solid {c['border']};
                border-radius: 6px;
                background: {c['bg']};
            }}
            QTabBar::tab {{
                background: {c['secondary_bg']};
                color: {c['text']};
                border: 1px solid {c['border']};
                border-bottom: none;
                border-top-left-radius: 5px;
                border-top-right-radius: 5px;
                padding: 6px 14px;
                margin-right: 2px;
            }}
            QTabBar::tab:selected {{
                background: {c['bg']};
                border-bottom: 2px solid {active_accent};
            }}
            QMenuBar {{
                background: {c['secondary_bg']};
                color: {c['text']};
            }}
            QMenuBar::item {{
                background: {c['secondary_bg']};
                color: {c['text']};
                padding: 4px 10px;
            }}
            QMenuBar::item:selected {{
                background: {c['bg']};
                color: {c['text']};
                border: 1px solid {active_accent};
            }}
            QMenu {{
                background: {c['secondary_bg']};
                color: {c['text']};
                border: 1px solid {c['border']};
            }}
            QMenu::item {{
                background: transparent;
                color: {c['text']};
                padding: 4px 24px 4px 8px;
            }}
            QMenu::item:selected {{
                background: {c['bg']};
                color: {c['text']};
                border: 1px solid {active_accent};
            }}
        """)

        if getattr(self, "speed_graph", None) is not None:
            self.speed_graph.set_accent_color(active_accent)
        if getattr(self, "player_widget", None) is not None:
            self.player_widget.set_accent_color(active_accent)

    # ---------- автообновление компонентов ----------

    def _toggle_auto_update(self, checked):
        self.auto_update_components = bool(checked)
        self._save_settings()

    def _update_components_now(self):
        try:
            if self.update_thread is not None and self.update_thread.isRunning():
                return
        except RuntimeError:
            self.update_thread = None
        self._log("Обновляю yt-dlp до последней версии...", "DL")
        self.update_thread = UpdateCheckThread(mode="download", parent=self)
        self.update_thread.logLine.connect(self._log)
        self.update_thread.updateFinished.connect(self._on_update_finished)
        self.update_thread.checkFinished.connect(self._on_check_finished)
        self.update_thread.finished.connect(self.update_thread.deleteLater)
        self.update_thread.start()

    def _check_components_auto(self):
        try:
            if self.update_thread is not None and self.update_thread.isRunning():
                return
        except RuntimeError:
            self.update_thread = None
        self.update_thread = UpdateCheckThread(mode="check", parent=self)
        self.update_thread.checkFinished.connect(self._on_check_finished)
        self.update_thread.finished.connect(self.update_thread.deleteLater)
        self.update_thread.start()

    def _on_check_finished(self, current, latest, binary):
        self.settings.setValue("last_ytdlp_check_ts", time.time())
        try:
            if self.update_thread is not None and self.update_thread.isRunning():
                return
        except RuntimeError:
            pass
        self.update_thread = None
        if not latest and binary:
            return
        if not binary:
            self._log("Бинарный yt-dlp не найден.", "WARN")
            if self.auto_update_components:
                self._update_components_now()
            return
        if current and latest and not _version_newer(latest, current):
            self._log(f"yt-dlp актуален: {current}", "DL")
            return
        if not self.auto_update_components:
            ans = QMessageBox.question(
                self, "Обновление компонентов",
                f"Доступна новая версия yt-dlp: {latest}\n"
                f"(установлена: {current or 'неизвестно'})\n\n"
                "Обновить сейчас?")
            if ans == QMessageBox.Yes:
                self._update_components_now()
            return
        self._log(f"Новая версия yt-dlp: {latest} (текущая: {current}). "
                  "Обновляю...", "DL")
        self._update_components_now()

    def _on_update_finished(self, ok, message):
        self._log(message, "DL" if ok else "WARN")
        self.tray.showMessage(
            tr("app_title"), message,
            QSystemTrayIcon.Information if ok
            else QSystemTrayIcon.Critical, 4000)

    # ---------- управление ссылками, сортировкой, парсером и диском ----------

    def _update_free_space(self):
        try:
            usage = shutil.disk_usage(self.download_path)
            free_gb = usage.free / (1024 ** 3)
            self.lbl_free_space.setText(f"Свободно на диске: {free_gb:.1f} ГБ")
            if free_gb < 2.0:
                self.lbl_free_space.setStyleSheet("color: #c00000; font-weight: bold;")
            else:
                self.lbl_free_space.setStyleSheet("color: gray;")
        except Exception:
            self.lbl_free_space.setText("")

    def _open_page_parser(self):
        first_url = next((l.strip() for l in self.url_edit.toPlainText().splitlines() if l.strip()), "")
        dlg = PageMediaParserDialog(first_url, self)
        if dlg.exec() == QDialog.Accepted and dlg.selected_urls:
            existing = [l.strip() for l in self.url_edit.toPlainText().splitlines() if l.strip()]
            added = 0
            for u in dlg.selected_urls:
                if u not in existing:
                    existing.append(u)
                    added += 1
            self.url_edit.setPlainText("\n".join(existing))
            self._log(f"Из парсера страницы добавлено ссылок: {added}", "DL")

    def _check_history_duplicates(self, urls):
        history = self._history_entries()
        hist_map = {h.get("url", ""): h.get("date", "") for h in history if h.get("url")}
        dups = [(u, hist_map[u]) for u in urls if u in hist_map]
        if not dups:
            return urls
        sample = "\n".join(f" • {u[:55]} (скачано {dt})" for u, dt in dups[:5])
        box = QMessageBox(self)
        box.setWindowTitle("Обнаружены повторные ссылки")
        box.setText(f"Найдено ссылок, которые вы уже скачивали ранее ({len(dups)} шт.):\n\n{sample}\n\nКак поступить?")
        btn_skip = box.addButton("Пропустить повторы", QMessageBox.AcceptRole)
        box.addButton("Скачать всё равно", QMessageBox.ActionRole)
        btn_cancel = box.addButton("Отмена", QMessageBox.RejectRole)
        box.exec()
        clicked = box.clickedButton()
        if clicked == btn_cancel:
            return []
        if clicked == btn_skip:
            dup_set = {u for u, _ in dups}
            return [u for u in urls if u not in dup_set]
        return urls

    def _paste_from_clipboard(self):
        text = QApplication.clipboard().text().strip()
        if not text or len(text) >= 2000:
            self._log("Буфер обмена пуст или содержит слишком много текста.",
                      "WARN")
            return
        normalized = normalize_url(text.splitlines()[0].strip())
        if not normalized:
            return
        existing = [l.strip() for l in
                    self.url_edit.toPlainText().splitlines() if l.strip()]
        if normalized in existing:
            self._log("Эта ссылка уже есть в списке.", "WARN")
            return
        existing.append(normalized)
        self.url_edit.setPlainText("\n".join(existing))
        self.status_label.setText("Ссылка из буфера добавлена в конец списка")
        self.status_label.setStyleSheet("color: gray;")
        self._log("Ссылка из буфера добавлена в конец списка.", "DL")

    def _clear_urls(self):
        self.url_edit.clear()
        self.status_label.setText(tr("status_ready"))
        self.status_label.setStyleSheet("color: gray;")
        self.progress.setValue(0)
        self.progress.setFormat(tr("status_ready"))

    def toggle_auto_sort(self, checked):
        self.auto_sort = bool(checked)
        self._save_settings()
        state = "включена" if self.auto_sort else "выключена"
        self._log(f"Автосортировка после загрузки {state}.", "DL")

    def sort_folder_now(self):
        if not os.path.isdir(self.download_path):
            QMessageBox.information(self, tr("app_title"),
                                    "Папка загрузок не найдена")
            return
        moved, errors = sort_folder(self.download_path, submode=self.sort_submode)
        if moved:
            msg = f"Успешно! Перемещено {len(moved)} файлов."
        else:
            msg = "Новых файлов для сортировки не найдено."
        if errors:
            msg += "\n\nНе удалось переместить:\n" + "\n".join(errors[:10])
        QMessageBox.information(self, "Сортировка", msg)
        self._log(f"Сортировка: перемещено {len(moved)} файлов",
                  "DL" if moved else "")

    def _auto_sort_downloaded(self, expected_path):
        if not expected_path:
            return ""
        target = ""
        if os.path.isfile(expected_path):
            target = expected_path
        elif os.path.isdir(self.download_path):
            stem = os.path.splitext(os.path.basename(expected_path))[0]
            for name in os.listdir(self.download_path):
                full = os.path.join(self.download_path, name)
                if os.path.isfile(full) and \
                        os.path.splitext(name)[0] == stem and \
                        classify_file(name) is not None:
                    target = full
                    break
        if not target:
            return ""
        if not self.auto_sort or self.whole_playlist:
            return target
        try:
            dst = sort_file(target, submode=self.sort_submode,
                            author=self.last_uploader)
            if dst:
                self._log(
                    f"Автосортировка: {os.path.basename(target)} -> "
                    f"{os.path.basename(os.path.dirname(dst))}", "DL")
                return dst
        except OSError as e:
            self._log(f"Не удалось отсортировать файл: {e}", "ERROR")
        return target

    def _toggle_clipboard_watch(self, checked):
        self.watch_clipboard = checked
        self._save_settings()
        if checked:
            self._log("Слежение за буфером обмена включено.", "DL")
        else:
            self._log("Слежение за буфером обмена выключено.", "WARN")

    def _watch_clipboard(self):
        if not self.watch_clipboard:
            return
        text = QApplication.clipboard().text().strip()
        if not text or text == self._last_clip or len(text) >= 2000:
            return
        self._last_clip = text
        normalized = normalize_url(text)
        if not is_media_url(normalized):
            return
        self.url_edit.setPlainText(normalized)
        if self.isVisible() and not self.isMinimized():
            self.status_label.setText("Ссылка из буфера обмена подставлена")
            self.status_label.setStyleSheet("color: gray;")
        else:
            self.tray.showMessage(
                tr("app_title"),
                "Ссылка на медиа в буфере — подставлена в программу",
                QSystemTrayIcon.Information, 3000)

    def _prefill_from_clipboard(self):
        text = QApplication.clipboard().text().strip()
        if text and len(text) < 2000:
            normalized = normalize_url(text)
            if is_media_url(normalized) or text.startswith("http"):
                self.url_edit.setPlainText(normalized)
                self.url_edit.selectAll()

    def _toggle_playlist(self, checked):
        self.whole_playlist = bool(checked)
        self._save_settings()

    def _load_urls_from_file(self):
        path, _ = QFileDialog.getOpenFileName(
            self, "Выберите файл со списком ссылок", "",
            "Текстовые файлы (*.txt);;Все файлы (*)")
        if not path:
            return
        self._import_txt_urls(path)

    def _import_txt_urls(self, path):
        try:
            raw = read_text_file_auto(path)
        except OSError as e:
            QMessageBox.warning(
                self, "Не удалось прочитать файл", f"{path}\n\n{e}")
            return 0
        lines = [l.strip() for l in raw.splitlines()
                 if l.strip() and not l.strip().startswith("#")]
        if not lines:
            QMessageBox.information(
                self, "Файл пуст",
                "В файле не найдено ни одной строки со ссылкой.")
            return 0
        current = self.url_edit.toPlainText().strip()
        self.url_edit.setPlainText(
            (current + "\n" + "\n".join(lines)).strip()
            if current else "\n".join(lines))
        self._log(f"Из файла добавлено {len(lines)} ссылок: "
                  f"{os.path.basename(path)}", "DL")
        return len(lines)

    def dragEnterEvent(self, event):
        if event.mimeData().hasText() or event.mimeData().hasUrls():
            event.acceptProposedAction()

    def dropEvent(self, event):
        if event.mimeData().hasUrls():
            urls = event.mimeData().urls()
            txt_paths = [u.toLocalFile() for u in urls
                         if u.isLocalFile() and
                         u.toLocalFile().lower().endswith(".txt")]
            if txt_paths:
                for p in txt_paths:
                    self._import_txt_urls(p)
                if len(txt_paths) == len(urls):
                    return
            text = "\n".join(u.toString() for u in urls)
        elif event.mimeData().hasText():
            text = event.mimeData().text().strip()
        else:
            text = ""
        if text:
            current = self.url_edit.toPlainText().strip()
            self.url_edit.setPlainText(
                (current + "\n" + text).strip() if current else text)

    def _pick_cookie_file(self):
        path, _ = QFileDialog.getOpenFileName(
            self, "Выберите cookies.txt", self.cookies_file,
            "Cookies (*.txt);;Все файлы (*)")
        if path:
            self.cookies_file = path
            self._save_settings()
            self._log(f"Файл куки выбран: {path}", "DL")
            self._update_cookie_widgets()

    def _update_cookie_widgets(self):
        is_file_mode = self.browser_combo.currentText() == "файл cookies.txt"
        self.btn_cookie_file.setVisible(is_file_mode)
        if is_file_mode and self.cookies_file:
            name = self.cookies_file.replace("\\", "/").split("/")[-1]
            self.btn_cookie_file.setText("Файл: " + name)
        else:
            self.btn_cookie_file.setText(tr("btn_pick_cookie"))

    def _on_browser_change(self, *_):
        self.browser = self.browser_combo.currentText()
        self._save_settings()
        self._update_cookie_widgets()
        if self.browser == "файл cookies.txt" and not self.cookies_file:
            self._log("Выберите файл cookies.txt кнопкой «Выбрать файл...».", "WARN")
        elif self.browser in ("chrome", "edge", "opera", "brave",
                              "vivaldi", "chromium", "whale"):
            self._log("Внимание: Chrome с версии 127 шифрует куки. "
                      "Если не заработает — используйте Firefox или cookies.txt.", "WARN")

    def _change_path(self):
        path = QFileDialog.getExistingDirectory(
            self, tr("btn_change_path"), self.download_path)
        if path:
            self.download_path = path
            self.path_display.setText(path)
            self._save_settings()
            self._update_free_space()

    def _open_download_dir(self):
        if os.path.isdir(self.download_path):
            QDesktopServices.openUrl(QUrl.fromLocalFile(self.download_path))

    def clear_logs(self):
        self.log_text.clear()
        self._log("Логи очищены.", "DL")

    def _log(self, text, tag=""):
        color = get_color_for_tag(tag, self.dark_theme,
                                  self.custom_text or None)
        safe = html.escape(text)
        self.log_text.append(f'<span style="color: {color}">{safe}</span>')
        sb = self.log_text.verticalScrollBar()
        sb.setValue(sb.maximum())

    # ---------- очередь загрузок, планировщик и автовыключение ----------

    def _check_schedule_timer(self):
        if not self.sched_check.isChecked() or self.active_worker is not None:
            return
        now_hm = datetime.now().strftime("%H:%M")
        target_hm = self.sched_time.time().toString("HH:mm")
        if now_hm == target_hm:
            self.sched_check.setChecked(False)
            self._log(f"Сработал планировщик ({target_hm}): запускаю очередь!", "DL")
            self._start_download()

    def _trigger_auto_shutdown(self):
        if not self.shutdown_check.isChecked():
            return
        self.shutdown_check.setChecked(False)
        if os.name == "nt":
            subprocess.Popen(["shutdown", "/s", "/t", "30",
                              "/c", "UniversalDownloader: все загрузки завершены. Выключение через 30 сек."])
            ans = QMessageBox.warning(
                self, "Автовыключение ПК",
                "Все загрузки завершены. Компьютер выключится через 30 секунд.\n"
                "Нажмите «Отмена», чтобы прервать выключение.",
                QMessageBox.Cancel, QMessageBox.Cancel)
            if ans != QMessageBox.Ok:
                subprocess.Popen(["shutdown", "/a"])
                self._log("Автовыключение ПК отменено пользователем.", "WARN")

    def _start_download(self):
        if self.active_worker is not None:
            return
        raw_lines = [l.strip() for l in self.url_edit.toPlainText().splitlines()
                     if l.strip()]
        if not raw_lines:
            QMessageBox.warning(self, tr("tab_downloader"),
                                "Вставьте хотя бы одну ссылку.")
            return
        lines = [normalize_url(l) for l in raw_lines]
        lines = self._check_history_duplicates(lines)
        if not lines:
            return
        self.url_edit.setPlainText("\n".join(lines))
        self.pending_jobs = lines
        self.total_jobs = len(lines)
        self.batch_conflict_action = None
        self.queue_seen_stems = set()
        self.reserved_titles = set()
        self.completed_jobs = 0
        self.failed_jobs = 0
        self._cancelling = False
        self.progress.setValue(0)
        self.progress.setFormat("Ожидание...")
        self.btn_start.setEnabled(False)
        self.btn_cancel.setEnabled(True)
        self._log(f"В очереди {self.total_jobs} ссылок.", "DL")
        self._start_next_job()

    def _start_next_job(self):
        if not self.pending_jobs:
            self._on_all_done()
            return
        url = self.pending_jobs[0]
        self.current_url = url
        self.last_title = ""
        self.last_uploader = ""
        pos = self.total_jobs - len(self.pending_jobs) + 1
        self.status_label.setText(f"Запуск... ({pos} из {self.total_jobs})")
        self.status_label.setStyleSheet("color: gray;")
        self.progress.setValue(0)
        self.progress.setFormat(f"Задание {pos} из {self.total_jobs}")

        try:
            min_dur = int(self.filter_min_dur.text().strip() or 0)
        except ValueError:
            min_dur = 0
        try:
            days_lim = int(self.filter_days.text().strip() or 0)
        except ValueError:
            days_lim = 0
        rate_str, rate_bytes = self.rate_limit_combo.currentData() or ("", 0)

        self.active_worker = DownloadThread(
            url, is_video_url(url), self.browser_combo.currentText(),
            self.download_path, self.last_quality_label,
            cookies_file=self.cookies_file,
            whole_playlist=self.playlist_check.isChecked(),
            conflict_mode=self.conflict_mode,
            batch_conflict_action=self.batch_conflict_action,
            queue_seen_stems=self.queue_seen_stems,
            reserved_titles=self.reserved_titles,
            sponsorblock=self.sponsorblock_check.isChecked(),
            trim_start=self.dl_trim_start.text(),
            trim_end=self.dl_trim_end.text(),
            filename_template=self.tmpl_combo.currentData(),
            min_duration_min=min_dur,
            days_limit=days_lim,
            reject_words=self.filter_reject.text(),
            rate_limit_str=rate_str,
            rate_limit_bytes=rate_bytes)
        self.active_worker.logLine.connect(self._log)
        self.active_worker.statusChanged.connect(self._on_status)
        self.active_worker.progressChanged.connect(self._on_progress)
        self.speed_graph.clear()
        self.active_worker.speedChanged.connect(self.speed_graph.add_sample)
        self.active_worker.qualityRequested.connect(self._on_quality_request)
        self.active_worker.choiceRequested.connect(self._on_choice_request)
        self.active_worker.infoReady.connect(
            lambda t: setattr(self, "last_title", t))
        self.active_worker.uploaderReady.connect(
            lambda a: setattr(self, "last_uploader", a))
        self.active_worker.finished2.connect(self._on_job_finished)
        self.active_worker.finished.connect(self.active_worker.deleteLater)
        self.active_worker.start()

    def _cancel_download(self):
        if self.active_worker is not None:
            self._cancelling = True
            self.active_worker.cancel()
            self._log("Отмена загрузки...", "WARN")

    def _cancel_current_task(self):
        if self.tabs.currentIndex() == 2:
            if self.convert_thread is not None and \
                    self.convert_thread.isRunning():
                self._conv_cancel()
        else:
            self._cancel_download()

    def _on_status(self, text, color):
        self.status_label.setText(text)
        self.status_label.setStyleSheet(f"color: {color};")

    def _on_progress(self, value, eta):
        self.progress.setValue(int(value * 10))
        self.progress.setFormat(f"{value:.1f}%   {eta}")

    def _on_quality_request(self, presets, default_index, info):
        if self.active_worker is None:
            return
        dlg = QualityDialog(self, presets, default_index, info)
        idx = dlg.exec_return()
        if 0 <= idx < len(presets):
            self.last_quality_label = presets[idx].get(
                "base", presets[idx]["label"])
            self._save_settings()
        self.active_worker.set_dialog_result(idx)

    def _on_choice_request(self, title, message, options):
        if self.active_worker is None:
            return
        dlg = ChoiceDialog(self, title, message, options)
        choice, apply_all = dlg.exec_return()
        if apply_all and choice:
            self.batch_conflict_action = choice
        self.active_worker.set_dialog_result((choice, apply_all) if choice else None)

    def _on_job_finished(self, error, expected_path, cancelled):
        worker = self.active_worker
        if worker is not None:
            if getattr(worker, "custom_title", ""):
                self.reserved_titles.add(worker.custom_title)
            self.queue_seen_stems.update(getattr(worker, "queue_seen_stems", set()))
        self.active_worker = None
        url = self.current_url
        if self.pending_jobs:
            self.pending_jobs.pop(0)
        self._update_free_space()
        if cancelled:
            self._cancelling = False
            self.pending_jobs = []
            self.total_jobs = 0
            self.progress.setValue(0)
            self.progress.setFormat(tr("status_ready"))
            self.status_label.setText(tr("status_cancel"))
            self.status_label.setStyleSheet("color: gray;")
            self.btn_start.setEnabled(True)
            self.btn_cancel.setEnabled(False)
            self._log("Загрузка отменена.", "WARN")
            return
        if error:
            self.failed_jobs += 1
            self.status_label.setText(tr("status_error"))
            self.status_label.setStyleSheet("color: #c00000;")
            self._log(f"ОШИБКА ({url[:70]}): {error}", "ERROR")
            self._show_error_dialog(error)
            self.tray.showMessage(tr("app_title"), "Ошибка загрузки",
                                  QSystemTrayIcon.Critical, 3000)
        else:
            self.completed_jobs += 1
            self.progress.setValue(1000)
            self.progress.setFormat(tr("status_done"))
            self.status_label.setText(tr("status_done"))
            self.status_label.setStyleSheet("color: #1a6b1a;")
            self._log(f"Готово: {url[:70]}", "DL")
            final_path = self._auto_sort_downloaded(expected_path) or ""
            self._last_saved_path = final_path
            self._add_history_entry(url, final_path)
            self.tray.showMessage(tr("app_title"),
                                  "Загрузка успешно завершена",
                                  QSystemTrayIcon.Information, 4000)
            if not self.pending_jobs and not self.whole_playlist:
                self._offer_summary(url)
        remaining = len(self.pending_jobs)
        if remaining:
            self._log(f"В очереди ещё {remaining} ссылок.", "DL")
            self._start_next_job()
        else:
            self._on_all_done()

    def _on_all_done(self):
        self.btn_start.setEnabled(True)
        self.btn_cancel.setEnabled(False)
        self.progress.setValue(0)
        self.progress.setFormat(tr("status_ready"))
        self.status_label.setText(tr("status_ready"))
        self.status_label.setStyleSheet("color: gray;")
        if self.total_jobs == 0:
            return
        summary = f"Готово: {self.completed_jobs} из {self.total_jobs}"
        if self.failed_jobs:
            summary += f", с ошибками: {self.failed_jobs}"
        self._log(summary, "DL" if not self.failed_jobs else "WARN")

        if self.shutdown_check.isChecked():
            self.total_jobs = 0
            self.completed_jobs = 0
            self.failed_jobs = 0
            self._trigger_auto_shutdown()
            return

        if self.completed_jobs > 0:
            box = QMessageBox(self)
            box.setWindowTitle("Очередь завершена")
            box.setText(
                f"{summary}\n\nФайлы сохранены в:\n{self.download_path}")
            open_btn = box.addButton(tr("btn_open_folder"),
                                     QMessageBox.AcceptRole)
            last = getattr(self, "_last_saved_path", "")
            ext = os.path.splitext(last)[1].lower() if last else ""
            can_play = bool(last) and os.path.isfile(last) and (
                ext in VIDEO_EXTENSIONS or ext in AUDIO_EXTENSIONS)
            play_btn = None
            if can_play:
                play_btn = box.addButton(
                    tr("history_open_player"), QMessageBox.ActionRole)
            box.addButton("ОК", QMessageBox.RejectRole)
            box.exec()
            clicked = box.clickedButton()
            if clicked == open_btn:
                QDesktopServices.openUrl(
                    QUrl.fromLocalFile(self.download_path))
            elif play_btn is not None and clicked == play_btn:
                self._open_in_player(last)
        self.total_jobs = 0
        self.completed_jobs = 0
        self.failed_jobs = 0
        self._last_saved_path = ""

    def _show_error_dialog(self, error):
        err_l = error.lower()
        if "could not copy" in err_l or "cookie database" in err_l or \
                "decrypt with dpapi" in err_l or "app-bound" in err_l:
            QMessageBox.warning(
                self, "Не удалось прочитать куки браузера",
                "Chrome и браузеры на его движке с версии 127 шифруют куки.\n\n"
                "Что делать:\n"
                "1. Выберите «файл cookies.txt»\n"
                "2. Или используйте Firefox — он читается напрямую")
        elif "sign in to confirm" in err_l or "not a bot" in err_l:
            QMessageBox.warning(
                self, "Сайт требует авторизацию",
                "Сайт считает запрос подозрительным.\n\n"
                "Как исправить:\n"
                "1. Укажите файл cookies.txt\n"
                "2. Убедитесь, что вы залогинены в браузере-источнике\n"
                "3. Проверьте настройки сети / прокси / туннеля")
        else:
            QMessageBox.critical(self, "Ошибка загрузки", error)

    # ================= Поиск медиа =================

    def _search_start(self):
        query = self.search_edit.text().strip()
        if not query:
            self._log("Введите запрос для поиска.", "WARN")
            self.search_edit.setFocus()
            return
        try:
            running = self.search_thread is not None and self.search_thread.isRunning()
        except RuntimeError:
            self.search_thread = None
            running = False
        if running:
            self._log("Предыдущий поиск ещё идёт — подождите пару секунд.",
                      "WARN")
            return
        source = self.search_source_combo.currentData()
        self.search_list.clear()
        self.search_all_results = []
        self.search_page = 0
        self.page_label.setText("Ищу...")
        self.btn_search_find.setEnabled(False)
        self.search_thread = SearchThread(
            query, source, self.browser_combo.currentText(),
            self.cookies_file)
        self.search_thread.resultReady.connect(self._search_results_ready)
        self.search_thread.searchDone.connect(self._search_finished)
        self.search_thread.finished.connect(self.search_thread.deleteLater)
        self._log(f"Идёт поиск ({self.search_source_combo.currentText()}): "
                  f"{query}", "DL")
        self.search_thread.start()

    def _search_results_ready(self, results):
        self.search_all_results = list(results or [])
        self.search_page = 0
        self._render_search_page()

    def _render_search_page(self):
        total = len(self.search_all_results)
        pages = max(1, (total + SEARCH_PAGE_SIZE - 1) // SEARCH_PAGE_SIZE)
        self.search_page = min(self.search_page, pages - 1)
        start = self.search_page * SEARCH_PAGE_SIZE
        chunk = self.search_all_results[start:start + SEARCH_PAGE_SIZE]
        self.search_list.clear()
        for r in chunk:
            if not isinstance(r, dict):
                continue
            if r.get("kind") == "file":
                line = r.get("title") or "Без названия"
                if r.get("resolution"):
                    line += f" [{r['resolution']}]"
            else:
                line = r.get("title") or "Без названия"
                if r.get("author"):
                    line += f" — {r['author']}"
                if r.get("duration"):
                    line += f" [{_format_duration(r['duration'])}]"
            item = QListWidgetItem(line)
            item.setData(Qt.UserRole, r)
            item.setToolTip(r.get("url", ""))
            self.search_list.addItem(item)
        if total:
            self.page_label.setText(
                f"Страница {self.search_page + 1} из {pages} "
                f"(всего {total})")
        else:
            self.page_label.setText("Результатов нет")
        self.btn_page_prev.setEnabled(self.search_page > 0)
        self.btn_page_next.setEnabled(self.search_page < pages - 1)
        self.search_list.setCurrentRow(0 if chunk else -1)

    def _search_prev_page(self):
        if self.search_page > 0:
            self.search_page -= 1
            self._render_search_page()

    def _search_next_page(self):
        self.search_page += 1
        self._render_search_page()

    def _search_finished(self, ok, message):
        self.search_thread = None
        self.btn_search_find.setEnabled(True)
        self._log(f"Поиск: {message}", "DL" if ok else "ERROR")

    def _search_selected(self):
        item = self.search_list.currentItem()
        if item is None:
            QMessageBox.information(
                self, tr("tab_search"), "Выберите результат в списке.")
            return None
        return item.data(Qt.UserRole)

    def _search_download(self):
        result = self._search_selected()
        if result is None:
            return
        url = result.get("url", "")
        if not url:
            return
        if self.active_worker is not None:
            self._search_add_to_queue()
            return
        self.url_edit.setPlainText(normalize_url(url))
        self.tabs.setCurrentIndex(0)
        self._start_download()

    def _search_add_to_queue(self, checked=False):
        result = self._search_selected()
        if result is None:
            return
        url = result.get("url", "")
        if not url:
            return
        normalized = normalize_url(url)
        existing = [l.strip() for l in
                    self.url_edit.toPlainText().splitlines() if l.strip()]
        if normalized in existing:
            self._log("Эта ссылка уже есть в очереди загрузок.", "WARN")
            return
        existing.append(normalized)
        self.url_edit.setPlainText("\n".join(existing))
        title = (result.get("title") or url)[:60]
        self._log(f"Добавлено в очередь: {title}", "DL")

    def _search_open_browser(self):
        result = self._search_selected()
        if result is None:
            return
        url = result.get("url", "")
        if url:
            QDesktopServices.openUrl(QUrl(url))

    # ================= Конвертер и редактор =================

    def _conv_add_files(self):
        paths, _ = QFileDialog.getOpenFileNames(
            self, tr("conv_add_files"), "", CONVERT_MEDIA_FILTER)
        if not paths:
            return
        added = 0
        for path in paths:
            if self.conv_list.add_media_path(path):
                added += 1
        if added:
            self._log(f"В конвертер добавлено файлов: {added}", "DL")
            self._conv_update_formats()
        else:
            self._log("Неподдерживаемые форматы в конвертер не добавляются.",
                      "WARN")

    def _conv_remove_selected(self):
        self.conv_list.remove_selected()
        self._conv_update_formats()

    def _conv_clear_list(self):
        self.conv_list.clear()
        self._conv_update_formats()

    def _conv_update_formats(self):
        files = self.conv_list.all_paths()
        current = self.conv_format_combo.currentData()
        self.conv_format_combo.blockSignals(True)
        self.conv_format_combo.clear()
        if not files:
            self.conv_format_combo.addItem(tr("conv_hint_initial"), None)
            self.conv_format_combo.setEnabled(False)
            self.conv_hint.setText(tr("conv_hint_initial"))
            self.conv_hint.setStyleSheet("color: gray;")
            self.btn_conv_start.setEnabled(False)
            self.conv_format_combo.blockSignals(False)
            self._conv_update_merge_state()
            return
        cats = set()
        for f in files:
            cat = classify_file(os.path.basename(f))
            if cat:
                cats.add(cat)
        if not cats:
            self.conv_format_combo.addItem(
                "Нет поддерживаемых файлов", None)
            self.conv_format_combo.setEnabled(False)
            self.conv_hint.setText(
                "В списке нет файлов поддерживаемых типов.")
            self.conv_hint.setStyleSheet("color: #c00000;")
            self.btn_conv_start.setEnabled(False)
            self.conv_format_combo.blockSignals(False)
            self._conv_update_merge_state()
            return
        codes = []
        hint = ""
        hint_color = "gray"
        if len(cats) == 1:
            only = next(iter(cats))
            if only == "photo":
                codes = list(IMAGE_TARGETS)
                hint = "В списке изображения — доступны форматы картинок."
            elif only == "audio":
                codes = list(AUDIO_TARGETS)
                hint = "В списке аудио — доступны аудиоформаты."
            else:
                codes = list(VIDEO_TARGETS) + list(AUDIO_TARGETS)
                hint = ("В списке видео — доступны видеоформаты и "
                        "аудиоформаты (извлечение звука).")
        else:
            has_photo = "photo" in cats
            has_media = "video" in cats or "audio" in cats
            if has_photo and has_media:
                self.conv_format_combo.addItem(
                    "Нет совместимых форматов", None)
                self.conv_format_combo.setEnabled(False)
                self.conv_hint.setText(
                    "В списке смешаны картинки и видео/аудио — "
                    "оставьте файлы одного типа.")
                self.conv_hint.setStyleSheet("color: #c00000;")
                self.btn_conv_start.setEnabled(False)
                self.conv_format_combo.blockSignals(False)
                self._conv_update_merge_state()
                return
            codes = list(AUDIO_TARGETS)
            hint = ("Добавлены видео и аудио — "
                    "доступны только аудиоформаты.")
            hint_color = "#b8860b"
        exts = {os.path.splitext(f)[1].lower() for f in files}
        if len(exts) == 1:
            src_ext = next(iter(exts))
            allow_same = {"jpg", "mp4_small", "mp4_vertical"}
            if self.conv_trim_check.isChecked():
                allow_same = set(codes)
            if self.conv_audio_check.isChecked() or \
                    self.conv_volume_slider.value() != 100 or \
                    self.conv_fade_check.isChecked() or \
                    self.conv_target_mb.text().strip() or \
                    self.conv_watermark.text().strip():
                allow_same = set(codes)
            codes = [c for c in codes
                     if not (CONVERT_EXT[c] == src_ext and c not in allow_same)]
        if not codes:
            self.conv_format_combo.addItem(
                "Файлы уже в этом формате", None)
            self.conv_format_combo.setEnabled(False)
            self.conv_hint.setText(
                "Файлы уже в выбранном формате — конвертация не требуется.")
            self.conv_hint.setStyleSheet("color: gray;")
            self.btn_conv_start.setEnabled(False)
            self.conv_format_combo.blockSignals(False)
            self._conv_update_merge_state()
            return
        for code in codes:
            label = next((lbl for c, lbl in CONVERT_FORMATS
                          if c == code), code)
            self.conv_format_combo.addItem(label, code)
        self.conv_format_combo.setEnabled(True)
        if current is not None:
            idx = self.conv_format_combo.findData(current)
            if idx >= 0:
                self.conv_format_combo.setCurrentIndex(idx)
            else:
                self.conv_format_combo.setCurrentIndex(0)
        else:
            self.conv_format_combo.setCurrentIndex(0)
        self.conv_hint.setText(hint)
        self.conv_hint.setStyleSheet(f"color: {hint_color};")
        self.btn_conv_start.setEnabled(True)
        self.conv_format_combo.blockSignals(False)
        self._conv_update_merge_state()

    def _conv_update_merge_state(self):
        files = self.conv_list.all_paths()
        can_merge = len(files) >= 2
        self.gb_conv_merge.setVisible(can_merge)
        if not can_merge:
            self.conv_merge_check.setChecked(False)

    def _conv_trim_toggled(self, checked):
        self.conv_trim_start.setEnabled(checked)
        self.conv_trim_end.setEnabled(checked)
        if checked and not self.conv_trim_start.text().strip():
            self.conv_trim_start.setText("00:00:00")
        self._conv_update_formats()

    def _conv_audio_toggled(self, checked):
        self.conv_audio_edit.setEnabled(checked)
        self.btn_conv_audio_pick.setEnabled(checked)
        self.conv_audio_replace_rb.setEnabled(checked)
        self.conv_audio_mix_rb.setEnabled(checked)

    def _conv_pick_audio_file(self):
        path, _ = QFileDialog.getOpenFileName(
            self, tr("conv_audio_pick"), "",
            "Аудио (*.mp3 *.m4a *.aac *.opus *.ogg *.wav *.flac);;"
            "Все файлы (*)")
        if path:
            self.conv_audio_edit.setText(path)

    def _conv_get_trim(self):
        if not self.conv_trim_check.isChecked():
            return "", "", ""
        start = self.conv_trim_start.text().strip()
        end = self.conv_trim_end.text().strip()
        if not start and not end:
            return "", "", "Заполните хотя бы одно поле обрезки."
        if start:
            s = parse_timecode(start)
            if s is None:
                return "", "", f"Некорректное время начала: «{start}»"
        if end:
            e = parse_timecode(end)
            if e is None:
                return "", "", f"Некорректное время конца: «{end}»"
            if start:
                s = parse_timecode(start)
                if s is not None and e <= s:
                    return "", "", \
                        "Время конца должно быть больше времени начала."
        return start, end, ""

    def _conv_toggle_same_dir(self, checked):
        self.convert_same_dir = bool(checked)
        self._save_settings()
        self._conv_update_dir_widgets()

    def _conv_pick_dir(self):
        path = QFileDialog.getExistingDirectory(
            self, tr("conv_pick_dir"), self.convert_dir)
        if path:
            self.convert_dir = path
            self.conv_dir_display.setText(path)
            self._save_settings()

    def _conv_update_dir_widgets(self):
        same = self.conv_same_dir_check.isChecked()
        self.conv_dir_display.setEnabled(not same)
        self.btn_conv_dir.setEnabled(not same)
        if same:
            self.conv_dir_display.setText("— та же папка, где исходный файл —")

    def _conv_set_widgets_enabled(self, enabled):
        self.btn_conv_add_files.setEnabled(enabled)
        self.btn_conv_remove.setEnabled(enabled)
        self.btn_conv_clear.setEnabled(enabled)
        self.conv_same_dir_check.setEnabled(enabled)
        self.conv_merge_check.setEnabled(enabled)
        if enabled:
            self._conv_update_formats()
            self._conv_update_dir_widgets()
        else:
            self.conv_format_combo.setEnabled(False)
            self.conv_dir_display.setEnabled(False)
            self.btn_conv_dir.setEnabled(False)
        self.conv_trim_check.setEnabled(enabled)
        if not enabled:
            self.conv_trim_start.setEnabled(False)
            self.conv_trim_end.setEnabled(False)
        else:
            self.conv_trim_start.setEnabled(
                self.conv_trim_check.isChecked())
            self.conv_trim_end.setEnabled(
                self.conv_trim_check.isChecked())
        self.conv_audio_check.setEnabled(enabled)
        self.conv_volume_slider.setEnabled(enabled)
        self.conv_fade_check.setEnabled(enabled)
        self.conv_target_mb.setEnabled(enabled)
        self.conv_watermark.setEnabled(enabled)
        if enabled:
            self._conv_audio_toggled(self.conv_audio_check.isChecked())

    def _conv_start(self):
        if self.convert_thread is not None and self.convert_thread.isRunning():
            return
        files = self.conv_list.all_paths()
        if not files:
            QMessageBox.warning(self, tr("tab_converter"),
                                "Добавьте хотя бы один файл в список.")
            return
        ffmpeg_dir = find_ffmpeg_dir()
        if ffmpeg_dir is None:
            try:
                ffmpeg_dir = download_ffmpeg(get_data_dir(), self._log)
            except Exception as e:
                QMessageBox.critical(self, "ffmpeg не найден", str(e))
                return
        self.ffmpeg_dir = ffmpeg_dir

        merge_mode = self.conv_merge_check.isChecked() and len(files) >= 2

        if merge_mode:
            out_name = self.conv_merge_name.text().strip() or "merged"
            out_name = re.sub(r'[<>:"/\\|?*]+', "_", out_name)
            if self.convert_same_dir:
                out_dir = os.path.dirname(files[0])
            else:
                out_dir = self.convert_dir
            if not os.path.isdir(out_dir):
                QMessageBox.warning(self, tr("tab_converter"),
                                    f"Папка вывода не существует:\n{out_dir}")
                return
            out_path = unique_output_path(out_dir, out_name, ".mp4")
            jobs = [{
                "merge": True,
                "files": files,
                "out": out_path,
                "fmt": "mp4",
            }]
            self._conv_launch(jobs, ffmpeg_dir)
            return

        fmt = self.conv_format_combo.currentData()
        if fmt is None:
            QMessageBox.warning(self, tr("tab_converter"),
                                "Выберите целевой формат конвертации.")
            return
        trim_start, trim_end, trim_err = self._conv_get_trim()
        if trim_err:
            QMessageBox.warning(self, tr("tab_converter"), trim_err)
            return
        volume = self.conv_volume_slider.value() / 100.0
        fade = self.conv_fade_check.isChecked()
        try:
            target_mb = float(
                self.conv_target_mb.text().strip().replace(",", ".") or 0)
        except ValueError:
            target_mb = 0.0
        watermark = self.conv_watermark.text().strip()

        audio_replace = ""
        audio_mode = "replace"
        if self.conv_audio_check.isChecked():
            audio_replace = self.conv_audio_edit.text().strip()
            if not audio_replace or not os.path.isfile(audio_replace):
                QMessageBox.warning(
                    self, tr("tab_converter"),
                    "Выберите существующий аудиофайл.")
                return
            audio_mode = ("replace" if self.conv_audio_replace_rb.isChecked()
                          else "mix")
        out_ext = CONVERT_EXT[fmt]
        allow_same = {"jpg", "mp4_small", "mp4_vertical"}
        if trim_start or trim_end or audio_replace or fade or \
                abs(volume - 1.0) > 0.01 or target_mb > 0 or watermark:
            allow_same = {c for c, _ in CONVERT_FORMATS}
        jobs, skipped = [], []
        for src in files:
            src_ext = os.path.splitext(src)[1].lower()
            if src_ext == out_ext and fmt not in allow_same:
                skipped.append(src)
                continue
            out_dir = (os.path.dirname(src)
                       if self.convert_same_dir else self.convert_dir)
            if not os.path.isdir(out_dir):
                QMessageBox.warning(
                    self, tr("tab_converter"),
                    f"Папка вывода не существует:\n{out_dir}")
                return
            jobs.append({
                "src": src,
                "fmt": fmt,
                "out_dir": out_dir,
                "start": trim_start,
                "end": trim_end,
                "volume": volume if abs(volume - 1.0) > 0.01 else None,
                "fade": fade,
                "audio_replace": audio_replace,
                "audio_mode": audio_mode,
                "target_mb": target_mb,
                "watermark": watermark,
            })
        if not jobs:
            QMessageBox.information(
                self, tr("tab_converter"),
                "Все файлы уже в выбранном формате.\n"
                "Пропущено файлов: " + str(len(skipped)))
            return
        if skipped:
            self._log(f"Пропущено (уже нужный формат): {len(skipped)}",
                      "WARN")
        self._conv_launch(jobs, ffmpeg_dir)

    def _conv_launch(self, jobs, ffmpeg_dir):
        self._cancelling = False
        self.convert_thread = ConvertThread(jobs, ffmpeg_dir)
        self.convert_thread.logLine.connect(self._log)
        self.convert_thread.statusChanged.connect(self._conv_status)
        self.convert_thread.progressChanged.connect(self._conv_progress)
        self.convert_thread.fileDone.connect(self._conv_file_done)
        self.convert_thread.overallDone.connect(self._conv_overall_done)
        self.convert_thread.finished.connect(self.convert_thread.deleteLater)
        self._conv_set_widgets_enabled(False)
        self.btn_conv_start.setEnabled(False)
        self.btn_conv_cancel.setEnabled(True)
        self.conv_progress.setValue(0)
        self.conv_progress.setFormat("Подготовка...")
        self._log(f"Запуск задачи: {len(jobs)} операций.", "DL")
        self.convert_thread.start()

    def _conv_cancel(self):
        if self.convert_thread is not None and self.convert_thread.isRunning():
            self._cancelling = True
            self.convert_thread.cancel()
            self._log("Отмена конвертации...", "WARN")
            self.conv_status.setText("Отмена конвертации...")

    def _conv_status(self, text, color):
        self.conv_status.setText(text)
        self.conv_status.setStyleSheet(f"color: {color};")

    def _conv_progress(self, idx, total, pct, note):
        self.conv_progress.setValue(int(pct * 10))
        self.conv_progress.setFormat(f"{note} — {pct:.1f}%")

    def _conv_file_done(self, src, dst, error):
        if not error and dst:
            self._log(f"  {os.path.basename(src)} → "
                      f"{os.path.basename(dst)}", "DL")

    def _conv_overall_done(self, cancelled, ok, failed):
        self.convert_thread = None
        self._cancelling = False
        self._conv_set_widgets_enabled(True)
        self.btn_conv_start.setEnabled(False)
        self.btn_conv_cancel.setEnabled(False)
        if cancelled:
            self.conv_progress.setValue(0)
            self.conv_progress.setFormat("Ожидание файлов")
            self.conv_status.setText("Конвертация отменена")
            self.conv_status.setStyleSheet("color: gray;")
            self._log("Конвертация отменена.", "WARN")
            self.tray.showMessage(tr("app_title"), "Конвертация отменена",
                                  QSystemTrayIcon.Warning, 3000)
            self._conv_update_formats()
            return
        total = ok + failed
        summary = f"Конвертация завершена: {ok} из {total}"
        if failed:
            summary += f", с ошибками: {failed}"
        self.conv_progress.setValue(1000)
        self.conv_progress.setFormat("Готово!")
        self.conv_status.setText(summary)
        self.conv_status.setStyleSheet(
            "color: #1a6b1a;" if not failed else "color: #c00000;")
        self._log(summary, "DL" if not failed else "WARN")
        self.tray.showMessage(
            tr("app_title"), summary,
            QSystemTrayIcon.Information if not failed
            else QSystemTrayIcon.Critical, 4000)
        self._conv_update_formats()

    # ================= Пересказ и Чат с видео =================

    def _toggle_ask_summary(self, checked):
        self.ask_summary = checked
        self._save_settings()

    def _summarize_from_field(self):
        raw_url = next((l.strip()
                        for l in self.url_edit.toPlainText().splitlines()
                        if l.strip()), "")
        if not raw_url:
            QMessageBox.warning(self, tr("menu_ai"),
                                "Вставьте ссылку на видео в поле сверху.")
            return
        self._start_summary(normalize_url(raw_url))

    def _summarize_local_file(self):
        path, _ = QFileDialog.getOpenFileName(
            self, tr("menu_summarize_local"),
            self.download_path, LOCAL_MEDIA_FILTER)
        if not path:
            return
        if not os.path.isfile(path):
            QMessageBox.warning(self, "Файл не найден", path)
            return
        self._start_summary(url="", local_path=path)

    def _offer_summary(self, url):
        if not is_video_url(url) or not self.ask_summary:
            return
        if self.summary_thread is not None and self.summary_thread.isRunning():
            return
        ans = QMessageBox.question(
            self, "Пересказ видео",
            "Не хотите ли получить пересказ только что скачанного видео?\n"
            "(анализ выполнится полностью локально)",
            QMessageBox.Yes | QMessageBox.No)
        if ans == QMessageBox.Yes:
            self._start_summary(url)

    def _start_summary(self, url, local_path=""):
        if self.summary_thread is not None and self.summary_thread.isRunning():
            self.summary_thread.cancel()
            self._log("Предыдущий анализ ещё останавливается — "
                      "подождите пару секунд и запустите снова.", "WARN")
            return
        if self.summary_thread is not None:
            self.summary_thread.deleteLater()
            self.summary_thread = None
        if self.summary_dialog is not None:
            self.summary_dialog.close()
        self.summary_dialog = SummaryDialog(self)
        self.summary_dialog.destroyed.connect(
            lambda *_: setattr(self, "summary_dialog", None))
        self.summary_thread = SummaryThread(
            url, self.browser_combo.currentText(), self.cookies_file,
            local_path=local_path)
        self.summary_thread.progressLine.connect(self._on_summary_line)
        self.summary_thread.progressVal.connect(self._on_summary_progress)
        self.summary_thread.transcriptReady.connect(self._on_summary_transcript)
        self.summary_thread.summaryDone.connect(self._on_summary_done)
        self.summary_thread.finished.connect(self.summary_thread.deleteLater)
        self.summary_dialog.show()
        self.summary_thread.start()

    def _on_summary_transcript(self, text, model_path):
        if self.summary_dialog is not None:
            self.summary_dialog.set_transcript_context(text, model_path)

    def _on_summary_line(self, text):
        if self.summary_dialog is not None:
            self.summary_dialog.append_log(text)

    def _on_summary_progress(self, pct):
        if self.summary_dialog is not None:
            self.summary_dialog.set_progress(pct)

    def _on_summary_done(self, ok, text):
        if self.summary_dialog is None:
            return
        if ok:
            self.summary_dialog.set_summary(text)
            self.tray.showMessage(tr("app_title"), "Пересказ готов",
                                  QSystemTrayIcon.Information, 4000)
        else:
            self.summary_dialog.show_error(text)

    def _show_history(self):
        HistoryDialog(self, self._history_entries()).exec()

    def _open_in_player(self, path):
        if not path or not os.path.isfile(path):
            QMessageBox.warning(
                self, "Файл не найден",
                f"Не удалось найти файл:\n{path}")
            return
        if getattr(self, "player_widget", None) is None:
            return
        self.tabs.setCurrentIndex(3)
        self.player_widget.load_and_play(path)

    # ---------- закрытие окна ----------

    def _force_quit(self):
        try:
            if self.update_thread is not None and self.update_thread.isRunning():
                self.update_thread.quit()
                self.update_thread.wait(1500)
        except RuntimeError:
            pass
        if getattr(self, "net_manager", None) is not None:
            self.net_manager.stop_tunnel()
        self.tray.hide()
        QApplication.quit()

    def closeEvent(self, event: QCloseEvent):
        if getattr(self, "player_widget", None) is not None:
            try:
                self.player_widget.stop_and_release()
            except Exception:
                pass
        if self.active_worker is not None and self.active_worker.isRunning():
            answer = QMessageBox.question(
                self, "Загрузка идёт",
                "Загрузка ещё не завершена. Свернуть в трей и продолжить?\n"
                "(«No» — отменить загрузку и выйти)")
            if answer == QMessageBox.Yes:
                event.ignore()
                self.hide()
                self.tray.showMessage(
                    tr("app_title"),
                    "Программа свёрнута в трей — загрузка продолжается",
                    QSystemTrayIcon.Information, 3000)
                return
            self._cancelling = True
            self.pending_jobs = []
            self.active_worker.cancel()
            QApplication.closeAllWindows()
            self.active_worker.wait()
        try:
            running = self.search_thread is not None and self.search_thread.isRunning()
        except RuntimeError:
            self.search_thread = None
            running = False
        if running:
            self.search_thread.quit()
            self.search_thread.wait(2000)
        if self.author_feed_thread is not None and \
                self.author_feed_thread.isRunning():
            self.author_feed_thread.cancel()
            self.author_feed_thread.wait()
        if self.convert_thread is not None and self.convert_thread.isRunning():
            answer = QMessageBox.question(
                self, "Конвертация идёт",
                "Конвертация ещё не завершена. Отменить её и выйти?\n"
                "(«No» — остаться в программе)")
            if answer == QMessageBox.No:
                event.ignore()
                return
            self.convert_thread.cancel()
            self.convert_thread.wait()
        if self.summary_thread is not None and self.summary_thread.isRunning():
            self.summary_thread.cancel()
            self.summary_thread.wait()
        try:
            if self.update_thread is not None and self.update_thread.isRunning():
                self.update_thread.quit()
                self.update_thread.wait(1500)
        except RuntimeError:
            pass
        if getattr(self, "net_manager", None) is not None:
            self.net_manager.stop_tunnel()
        event.accept()


# ----------------------------------------------------------------------------
# Точка входа
# ----------------------------------------------------------------------------

def _maybe_show_language_dialog():
    settings = QSettings(ORG_NAME, "App")
    saved = settings.value("language", "")
    if saved and saved in TRANSLATIONS:
        set_language(saved)
        return False
    dlg = LanguageDialog(None, current=DEFAULT_LANGUAGE)
    if dlg.exec() == QDialog.Accepted:
        code = dlg.selected
    else:
        code = DEFAULT_LANGUAGE
    set_language(code)
    settings.setValue("language", code)
    return True


def _handle_make_ico():
    if "--make-ico" not in sys.argv:
        return False
    app = QApplication.instance() or QApplication(sys.argv)
    path = ensure_static_ico()
    if path and os.path.isfile(path):
        print(f"ICO-файл создан: {path}")
        code = 0
    else:
        print("Не удалось создать ICO-файл")
        code = 1
    QTimer.singleShot(0, app.quit)
    app.exec()
    sys.exit(code)


def main():
    os.environ.setdefault("QTWEBENGINE_DISABLE_SANDBOX", "1")
    if _handle_make_ico():
        return
    app = QApplication(sys.argv)
    app.setApplicationName(APP_NAME)
    app.setOrganizationName(ORG_NAME)
    try:
        if not os.path.isfile(get_static_ico_path()):
            ensure_static_ico()
    except Exception:
        pass
    server_name = "UniversalDownloader_SingleInstance_v2"
    probe_sock = QLocalSocket()
    probe_sock.connectToServer(server_name)
    if probe_sock.waitForConnected(300):
        probe_sock.write(b"SHOW")
        probe_sock.waitForBytesWritten(300)
        probe_sock.disconnectFromServer()
        sys.exit(0)

    _maybe_show_language_dialog()
    win = MainWindow()
    icon = make_app_icon(win.accent_color)
    app.setWindowIcon(icon)
    win.setWindowIcon(icon)
    app.setQuitOnLastWindowClosed(False)

    QLocalServer.removeServer(server_name)
    single_server = QLocalServer(win)
    single_server.listen(server_name)

    def _on_second_instance():
        conn = single_server.nextPendingConnection()
        if conn:
            conn.close()
        win.showNormal()
        win.raise_()
        win.activateWindow()

    single_server.newConnection.connect(_on_second_instance)
    win.show()
    sys.exit(app.exec())


if __name__ == "__main__":
    main()




