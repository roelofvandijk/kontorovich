#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$here/src"
plastex --config plastex.cfg --kpsewhich "$PWD/resolve-tex" --disable-images \
  --mathjax-url mathjax/tex-svg.js web.tex
cd "$here"
node assemble.mjs

