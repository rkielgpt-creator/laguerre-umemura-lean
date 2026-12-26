# Source provenance

The public source edition is Zenodo record 21910480, DOI 10.5281/zenodo.21910480, deposited 13 August 2026 (manuscript dated 12 August 2026), licensed CC BY 4.0.

The record lists the manuscript file `kielhorn_laguerre_wronskians_umemura.pdf` with MD5 `4d66fb93c7eb6bdd146c44a4dd45ca03` and the optional exact-arithmetic supplement `verify_supplement.py` with MD5 `e66538b752d1a61989b5bad2397394a2`. They are not bundled here.

The Lean files are independently developed formal statements and proofs of the published mathematical results. They are listed in `SOURCE-PROVENANCE.csv`. No unrelated research project or third-party unpublished source is included. The actual determinant definitions in the Challenge are the definitions compared against the Solution; no test script or external theorem assertion is an axiom.

The proof development uses the cited public mathematical identities as a guide, reconstructing the needed algebraic identities and analytic deductions within Lean.

This revision explicitly compares the exact bivariate specialization and the radial constants and finite-family uniform bounds in Theorem 1.2. The preserved old package is commit b8d3c3da8ee199b63fae65f2996665fcb4ad6172. All original proof modules are unchanged; a new joint-directional proof module combines already-proved directional, counting and nonzero branch results; the revised comparator names 37 statements. The additional four ray proofs were independently kernel checked in a narrower dependency closure, before the integrated full-release checks.
