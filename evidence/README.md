# JSP-000299 / Erdős #361 proof evidence

This is a public evidence bundle for the exact lower-limit
theorem. It is not a Lean verification and does not claim the full limit-point
set or Sun Prize acceptance. The individual manuscript proofs are in Markdown;
the finite verifiers are Python. `manifest.json` associates each released source
with the full Git commit and Git blob identity. `SHA256SUMS` authenticates the
materialized files relative to this directory.

    sha256sum -c SHA256SUMS
    python stage.py --stage

`stage.py` additionally verifies every released Git blob (SHA-1 over the Git blob
header plus the bytes) and copies the 18 Python sources unchanged to a common
`replay/` directory, so the two module-to-module imports resolve. Omit
`--stage` to only check integrity. Keep Python assertions enabled (do **not**
use Python's `-O` option) and cap BLAS thread counts:

    export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
    python replay/verify-first-central-outer-layers.py
    python replay/verify_37_84_outer_four_layers.py
    python replay/verify-cap-37-84-four-layer-boxes.py sparse288
    python replay/verify-cap-37-84-four-layer-boxes.py all

The first two commands were smoke-tested on the staged sources with
NumPy 2.3.5 and SciPy 1.17.0. The preceding independent review of the exact
fixed sources reproduced the last two commands, including all 297 interior
and 40 exterior four-layer checks. 
See the individual proof notes for commands and split coverage at other caps.
The ordinary grid and middle-box verifiers sometimes explicitly report
analytically covered exclusions; an exit code by itself is not a mathematical
claim that the excluded boxes were certified by that script.

The optimizer is a witness finder. Accepted bounds and infeasibility claims
are checked by exact rational operations. The guards linking each generated
row and excluded region to the problem remain mathematical lemmas in the
corresponding notes. The main paper and Lean files live separately.

Three references in older notes recover under these exact identities:
- 59/140 ordinary proof: `e7c7a448d942797098b6be1b633b15eb3eab6e22`, file
  `research/jsp-000299/cap-59-140-partial-upper.md`.
- 59/140 five-layer proof: `4a5a96a2b4d595ff387afed301700ccbbcdf3623`, file
  `research/jsp-000299/cap-59-140-five-phase-layers.md`.
- The early 2/5 discrete note at `2b55c2bc2b1539a2c2a878949881b59c6318bbb1`
  is named `two-fifths-discrete-apery-layer-certificates.md`.
