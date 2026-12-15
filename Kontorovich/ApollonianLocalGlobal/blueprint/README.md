# Integral Apollonian gaskets

Open [the standalone reader](../../../docs/index.html) directly in a browser. This single file includes the eight chapters, a comparison of the Lean proof with the paper, linked Lean excerpts, packing diagram and MathJax. It works offline.

Run `sh build.sh` with plasTeX, leanblueprint and Node.js on PATH. The chapter sources are in `src/chapters/`. The reader uses `src/reader.html.in`, `site.css`, `unit-gasket.svg`, the local MathJax bundle and the adjacent Lean and Markdown sources. The assembler checks the chapter contents and internal links before replacing the reader.

## GitHub Pages

The generator writes directly to `docs/index.html` at the repository root. Keep the empty `docs/.nojekyll` file alongside it. The intended Pages source is the `/docs` folder on `main`. Running `sh build.sh` updates the local file only.
