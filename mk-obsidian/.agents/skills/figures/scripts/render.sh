#!/bin/sh
# Render an SVG to a PNG with Quick Look. The PNG must stand outside the vault.
# Usage: render.sh <svg> <png>

set -eu

if [ "$#" -ne 2 ]; then
  echo "usage: render.sh <svg> <png>" >&2
  exit 1
fi

script_dir=$(CDPATH= cd -P -- "$(dirname "$0")" && pwd)
vault=$(CDPATH= cd -P -- "$script_dir/../../../.." && pwd)

if [ ! -d "$vault/wiki-nodes" ]; then
  echo "render.sh: the vault was not found at $vault" >&2
  exit 1
fi

svg_in=$1
png_in=$2

if [ ! -f "$svg_in" ]; then
  echo "render.sh: SVG not found: $svg_in" >&2
  exit 1
fi

svg_dir=$(CDPATH= cd -P -- "$(dirname "$svg_in")" && pwd)
svg="$svg_dir/$(basename "$svg_in")"

png_parent=$(dirname "$png_in")
if [ ! -d "$png_parent" ]; then
  echo "render.sh: PNG directory does not exist: $png_parent" >&2
  exit 1
fi
png_dir=$(CDPATH= cd -P -- "$png_parent" && pwd)
png="$png_dir/$(basename "$png_in")"

case "$png/" in
  "$vault/"*)
    echo "render.sh: refusing to write a PNG inside the vault: $png" >&2
    exit 1
    ;;
esac

tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT

qlmanage -t -s 1400 -o "$tmpdir" "$svg" >"$tmpdir/ql.log" 2>&1 || true

set -- "$tmpdir"/*.png
if [ "$#" -ne 1 ] || [ ! -f "$1" ]; then
  echo "render.sh: qlmanage did not write a PNG" >&2
  cat "$tmpdir/ql.log" >&2
  exit 1
fi

mv "$1" "$png"
