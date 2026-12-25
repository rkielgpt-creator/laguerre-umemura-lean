# Rectangular Laguerre Wronskians and generalized Umemura polynomials

Lean 4 formalization of Ryan Kielhorn's manuscript, *Rectangular Laguerre Wronskians and Generalized Umemura Polynomials: Discriminants, Painlevé V Root Rays, and Nonzero-Root Simplicity*, dated 13 August 2026, [Zenodo DOI 10.5281/zenodo.21910480](https://doi.org/10.5281/zenodo.21910480).

## Mathematical scope

The thirty declarations listed in `comparator.json` cover:

- Both exact discriminant formulas in Theorem 1.1, including their signs, numerical prefactors, and exceptional-parameter factors. The original Hankel determinant normalization, polynomial degree, and leading coefficient are also compared.
- Both Newton-boundary regimes, their weight-support characterizations, exact origin multiplicities, quantitative root-ray expansions, and complete local and full root-branch families (Theorem 1.2, Lemma 3.1, and Corollary 3.3).
- Nonzero-root simplicity for rectangular Laguerre Wronskians and the two Hermite applications, including the conjugate one-sided rectangular two-quotient case (Lemma 2.2 and Corollaries 1.3 and 1.4).
- The formal Laurent-series residue rigidity lemma for the fifth Painlevé sigma equation (Lemma 2.1).
- Degree, monicity, parameter reflection, both mixed bilinear Toda identities, both rational sigma representations, and nonzero-root simplicity for the actual generalized Umemura determinant (Section 7).

The formal proof of the discriminant formula reconstructs the relevant local orders and prefactor. The proof of Umemura nonzero-root simplicity is also available directly through the mixed Toda and Hirota relations and a parameter-shift argument. The actual rational Painlevé sigma representations are independently proved using the determinant identities, a formal rational-function derivative, the Hamiltonian, and equality of the constant term at infinity. There is no dependence on numerical verification or on an assumed family-specific sigma equation.

## Reproduction

The project is pinned to Lean 4.36.0-rc2 and the Mathlib revision in `lakefile.toml` and `lake-manifest.json`. The Challenge contains the mathematical definitions and statements and uses only canonical Mathlib imports. The Solution proves the same thirty statements using the formal proof modules in this repository. Deliberate placeholder proofs exist only in the Challenge, as required by Comparator.

```sh
lake build LaguerreChallenge LaguerreSolution
```

The configuration `comparator.json` names the exact paired modules and their compared declarations. The standard axioms allowed are `propext`, `Quot.sound`, and `Classical.choice`.

## Sources and attribution

The formalization is based on the published paper above, with the paper's notation and explicit determinant definitions. In particular, it credits the preceding work of Masuda, Ohta, and Kajiwara; Clarkson and Dunning; Clarkson, Dunning, and Mitchell; Bonneux, Dunning, and Stevens; and the Hermite Wronskian and discriminant literature listed in the paper. The original Zenodo manuscript and its exact-arithmetic supplement remain available at the cited DOI. The Lean source is an independent formalization of the mathematical results, not a redistribution of third-party Lean code.

Generative AI was used substantially in the formalization, including proof development, adversarial checking, and Lean implementation. Lean's kernel checks are independent of the language models' assertions. No human peer review or registry acceptance is implied by local verification.

License: CC BY 4.0. See `LICENSE`.
