@echo off
title IPTV Manager

cd /d "%~dp0"

echo Starting IPTV Manager...
echo.

python -u "%~dp0iptv_manager.py"

echo.
echo IPTV Manager has stopped.
