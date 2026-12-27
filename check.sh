#!/bin/sh
set -eu
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
version=$("$LEAN" --version)
case "$version" in
  "Lean (version 4.19.0,"*) echo "$version" ;;
  *) echo "Lean 4.19.0 required. Found $version" >&2; exit 1 ;;
esac
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|unsafe|native_decide)([^[:alnum:]_]|$)' ./*.lean; then
  exit 1
fi
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
export LEAN_PATH="$out"
for name in Rigidity General Extension Cycle Planes Reduced Count Support Four; do
  echo "$name"
  "$LEAN" -j1 -o "$out/$name.olean" "$name.lean"
done
