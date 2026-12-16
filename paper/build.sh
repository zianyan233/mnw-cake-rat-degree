#!/bin/sh
set -eu
cd "$(dirname "$0")"
export SOURCE_DATE_EPOCH=1797379200 FORCE_SOURCE_DATE=1 TZ=UTC
for pass in 1 2 3; do
  pdflatex -no-shell-escape -halt-on-error -interaction=nonstopmode main.tex
done
