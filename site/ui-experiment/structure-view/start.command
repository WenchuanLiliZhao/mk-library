#!/bin/bash
# Build the pages of the structure view, serve this directory on the loopback
# address, and open the index in the browser. Close the window, or press
# Control-C, to stop the server.

set -euo pipefail

here="$(cd "$(dirname "$0")" && pwd)"
cd "$here"

if ! command -v python3 >/dev/null 2>&1; then
  echo "python3 is not on the PATH."
  read -r -p "Press Return to close."
  exit 1
fi

echo "Building the pages from the vault."
if ! python3 build.py; then
  echo
  read -r -p "The build failed. Press Return to close."
  exit 1
fi

port=8765
while lsof -nP -iTCP:"$port" -sTCP:LISTEN >/dev/null 2>&1; do
  port=$((port + 1))
done

python3 -m http.server "$port" --bind 127.0.0.1 &
server=$!
trap 'kill "$server" 2>/dev/null || true' EXIT

url="http://127.0.0.1:${port}/index.html"
ready=0
for _ in 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20; do
  if curl -sf -o /dev/null "$url"; then
    ready=1
    break
  fi
  sleep 0.1
done

if [ "$ready" -ne 1 ]; then
  echo "The server did not start."
  read -r -p "Press Return to close."
  exit 1
fi

echo
echo "Serving $url"
echo "Close this window, or press Control-C, to stop."
open "$url"
wait "$server"
