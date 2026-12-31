# Reproducing version 1.0.0

Start in the extracted repository root. The source archive includes all input generators. No saved matrices, random online sources or GPU are required. A first installation of dependencies needs network access. Use a disposable environment and a writable temporary directory. The exact calculations run on one CPU core. The largest checks can take several minutes each.

## Check integrity first

From the root, verify the tracked files against SHA256SUMS with `sha256sum -c SHA256SUMS` or any equivalent SHA-256 tool. The manifest excludes itself. A separate release checksum file covers the archive and the stand-alone PDF. To avoid changing the distributed PDF, rebuild to a different file.

## Rank certificates and the rational example

Use CPython 3.13.7 with NumPy 2.3.2 for the tested configuration. Only the contact script uses NumPy. All runs use exact integers or fractions.

~~~sh
python -B checks/example.py
python -B checks/contact.py
python -B checks/supports.py
~~~

* The example checks 329 equal raw moments and a fifth-order change of 2900/121. A doubled displacement must fail at degree four.
* The contact program regenerates Table 2 at the maximum component count for each dimension from 7 through 15. `python -B checks/contact.py 7 9` runs the smallest case. The proof for other counts uses two completions. The program checks the pivot block, normals, contact kernel, square test and arithmetic bounds.
* The support program regenerates the 70 tests of Table 1. For one row, run `python -B checks/supports.py 4`. Each line must give rank equal to columns minus skew count. The column labels are the positive multidegrees on the selected support. The one- and two-block tests in degree four use the prime five, the other tests the prime two.
* The ranks certify nonzero minors. The arguments transferring them to general complex data are in Sections 4 and 5. The finite arithmetic and its encoding are external to Lean.

## Lean

The checked toolchain is Lean 4.33.1 on Linux with mathlib revision
`0df444a360eaa60ab8c11dca51a86af692955474`. The checker uses Python 3.10 or later and only its standard library.

If the matching Lean and mathlib environment is already active, with the dependency modules on LEAN_PATH, run from the repository root

~~~sh
python3 -B lean/check.py --fresh
~~~

For a new environment with elan and Lake, the pins are in the lean directory. The following is a setup route for readers without an existing dependency cache.

~~~sh
cd lean
lake update
lake exe cache get
lake env python3 -B check.py --fresh
~~~

The checker copies local sources into an empty temporary directory and builds each module in dependency order with one Lean thread. It checks the printed axiom reports and fixed statements, rejects six weaker statements and runs leanchecker on each module. With `--fresh` it also replays Main and all its imports into a fresh environment. A final PASS confirms these checks. See the [formal scope](lean/README.md) for external premises. Leanchecker is a kernel replay tool within Lean. It does not independently verify the numerical scripts.

## Paper

The included PDF was built with Tectonic 0.17.0 and the official JMLR preprint style. The style file itself is excluded. Obtain [jmlr2e.sty at the fixed revision](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) and save its original bytes in manuscript/. The helper verifies SHA-256 `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3`. In a Python environment with the dependencies from manuscript/requirements.txt, run

~~~sh
cd manuscript
python -B check_pdf.py paper.pdf
python -B build.py paper.tex --output rebuilt.pdf
python -B check_pdf.py rebuilt.pdf
~~~

With an existing Tectonic resource cache, add `--cached` to the build command for an offline run. Compilation uses a temporary directory. Timestamps and engine resources can change the file hash. Check the mathematical content, hyperlinks and page layout as well as the metadata. The preprint style conveys no publication status.
