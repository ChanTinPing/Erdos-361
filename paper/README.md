# Lower envelope for forbidden subset sums in a linear interval

Mathematical manuscript for JSP-000299 / Erdős Problem #361. The result is the
exact all-cap **lower limit** and convergence along every sequence with
least nondivisor tending to infinity. The previously known upper limit
is credited. This does not claim the full accumulation spectrum, a
finite-`n` formula for `0<c<1`. See the separate Lean project for the machine verification.

- `main.tex`: the theorem, twelve-piece table, constructions and upper-bound
  strategy, uniform semigroup reduction, exact complementary identity,
  Apéry and shifted Lev tools, the unbounded `m`-family, and the dense
  equality branch at the last cap.
- `proof-index.tex`: the complete finite-case proof map with pinned links.
- `references.bib`: prior work and method citations.
- `supplement.tex` and `make-supplement.py`: a separate, nine-section
  proof supplement using 28 immutable mathematical worksheets. These
  files include all finite-exception proof branches needed by the
  manuscript when built with the companion evidence packet.

From this directory, with TeX Live (AMS classes, Latin Modern, hyperref,
latexmk and BibTeX), Python 3 and Pandoc available, run:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build main.tex
python make-supplement.py --evidence /path/to/jsp-000299-evidence
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build supplement.tex
```

The evidence path is the directory containing `manifest.json` and
`sources/`. The supplement generator verifies the Git blob digest of
every input. It only typesets the sources; it does not run or modify
the mathematical certificates. Use the evidence packet's own README
and `stage.py --stage` to replay the exact-arithmetic checkers.

