# Rectangular Laguerre Wronskians and generalized Umemura polynomials

Lean 4 formalization of Ryan Kielhorn's manuscript, *Rectangular Laguerre Wronskians and Generalized Umemura Polynomials: Discriminants, Painlevé V Root Rays, and Nonzero-Root Simplicity*, manuscript dated 12 August 2026, deposited 13 August 2026, [Zenodo DOI 10.5281/zenodo.21910480](https://doi.org/10.5281/zenodo.21910480).

## Mathematical scope

The thirty-seven declarations listed in `comparator.json` cover:

- Both exact discriminant formulas in Theorem 1.1, including their signs, numerical prefactors, and exceptional-parameter factors. The original Hankel determinant normalization, polynomial degree, and leading coefficient are also compared.
- Both Newton-boundary regimes, their weight-support characterizations, exact origin multiplicities, quantitative root-ray expansions, and complete local and full root-branch families (Theorem 1.2, Lemma 3.1, and Corollary 3.3).
- Nonzero-root simplicity for rectangular Laguerre Wronskians and the two Hermite applications, including the conjugate one-sided rectangular two-quotient case (Lemma 2.2 and Corollaries 1.3 and 1.4).
- The formal Laurent-series residue rigidity lemma for the fifth Painlevé sigma equation (Lemma 2.1).
- Degree, monicity, parameter reflection, both mixed bilinear Toda identities, both rational sigma representations, and nonzero-root simplicity for the actual generalized Umemura determinant (Section 7).

### Precise statement scope

For m >= 0, n > 0 and the exceptional parameter mu = -j-n, 0 <= j <= m+n+1, the multiplicity of zero is min(j*n, (m+1)*(m+n+1-j)). The two Newton-boundary regimes are j <= m+1 and m+1 < j <= m+n+1. Put (J,N) = (j,n) in the first regime and (m+n+1-j,m+1) in the second. Their edge widths are h_r = J+N+1-2r, 1 <= r <= min(J,N). Along each fixed nonzero complex direction sigma, as real epsilon tends to zero from above, roots of T at mu = sigma*epsilon-j-n have the expansion rho_r*epsilon^(1/h_r)*w + O(epsilon^(2/h_r)), with rho_r > 0 and w^h_r = sigma*(-1)^(n+r) in the first regime or sigma*(-1)^(n+j-m+r-1) in the second. The coefficient C_(j,r) of equation (1.8) is obtained from the bivariate Wronskian, whose specialization is proved equal to the literal Hankel determinant. The amplitude is exactly rho_r = |C_(j,r)/C_(j,r-1)|^(1/h_r), as in equation (1.9), not merely an existential positive number. A single positive error constant and common neighborhood work over the entire actual directional origin-root family. The joint formal statement identifies precisely every h-th-root label, exact amplitude, separation from the nonzero remainder, convergence, exact degree-sized family, repetition-free root multiset, injectivity, and complete exhaustion for the same branch witnesses. In the branch statements, a common positive integer L divisible by every edge width makes the substitution mu = t^L-j-n. For sufficiently small nonzero complex t the origin branches t^(L/h_r)*v(t), with continuous v at zero and nonzero limiting coefficient, are distinct and exhaust exactly the roots in a fixed disk about zero. The full branch theorem adds differentiable branches through all original nonzero roots and exhausts every root, without repetitions. Every nonzero root of T for every complex mu is simple.

For probabilists' Hermite polynomials the Wronskian of the consecutive same-parity degree ladder N,N+2,...,N+2(r-1), r > 0, has origin multiplicity r(r-1)/2 for even N and r(r+1)/2 for odd N, and simple nonzero roots.

In the one-sided rectangular case m,q >= 0, n > 0, the direct degree list is the sorted union of 1,3,...,2(n+q)-1 and 2(m+1),2(m+2),...,2(m+n). In a finite full interval {0,...,k+2n+q-1} containing those 2n+q degrees, its conjugate degree list is the reflected complement: replace each omitted d by k+2n+q-1-d. The direct Wronskian has origin multiplicity q(q+1)/2; both it and the reflected-complement Wronskian have simple nonzero roots.

The actual monic generalized Umemura determinant U_(m,n)(a) has degree (m(m+1)+n(n+1))/2, reflection U_(m,n)(a)=U_(n,m)(-a-2(m+n)), and simple nonzero roots for all complex a. The diagonal mixed Toda identity uses U_(m+1,n+1)(a) paired with U_(m,n)(a+2), with bilinear coefficient m+n+2. The antidiagonal identity uses U_(m+1,n)(a) paired with U_(m,n+1)(a), coefficient m-n, with no parameter shift.

In the rational-function setting, write sigma = z*(U'/U)+z^2/16-(A+B+C)*z/4+A*B. The diagonal representation takes U = U_(m+1,n+1)(2*kappa) and (A,B,C) = (n+1+kappa,kappa-1/2,-m-3/2). The antidiagonal representation takes U = U_(m+1,n)(2*kappa) and (A,B,C) = (kappa-1/2,kappa+n,-m-3/2). Both satisfy the fifth Painleve sigma equation `(z*sigma'')^2 = (2*(sigma')^2+(A+B+C-z)*sigma'+sigma)^2 - 4*sigma'*(sigma'+A)*(sigma'+B)*(sigma'+C)` as rational-function identities.

Finally, a formal Laurent-series solution of this sigma equation with a pole at a nonzero center z0 has a simple pole with residue z0: its leading order is -1 and leading coefficient equals z0.

The formal proof of the discriminant formula reconstructs the relevant local orders and prefactor. The proof of Umemura nonzero-root simplicity is also available directly through the mixed Toda and Hirota relations and a parameter-shift argument. The actual rational Painlevé sigma representations are independently proved using the determinant identities, a formal rational-function derivative, the Hamiltonian, and equality of the constant term at infinity. There is no dependence on numerical verification or on an assumed family-specific sigma equation.

## Reproduction

The project is pinned to Lean 4.36.0-rc2 and the Mathlib revision in `lakefile.toml` and `lake-manifest.json`. The Challenge contains the mathematical definitions and statements and uses only canonical Mathlib imports. The Solution proves the same thirty-seven statements using the formal proof modules in this repository. Deliberate placeholder proofs exist only in the Challenge, as required by Comparator.

```sh
lake build LaguerreChallenge LaguerreSolution
```

The configuration `comparator.json` names the exact paired modules and their compared declarations. The standard axioms allowed are `propext`, `Quot.sound`, and `Classical.choice`.

## Sources and attribution

The formalization is based on the published paper above, with the paper's notation and explicit determinant definitions. In particular, it credits the preceding work of Masuda, Ohta, and Kajiwara; Clarkson and Dunning; Clarkson, Dunning, and Mitchell; Bonneux, Dunning, and Stevens; and the Hermite Wronskian and discriminant literature listed in the paper. The original Zenodo manuscript and its exact-arithmetic supplement remain available at the cited DOI. The Lean source is an independent formalization of the mathematical results, not a redistribution of third-party Lean code.

Generative AI was used substantially in the formalization, including proof development, adversarial checking, and Lean implementation. Lean's kernel checks are independent of the language models' assertions. No human peer review or registry acceptance is implied by local verification.

License: CC BY 4.0. See `LICENSE`.

The manuscript credits Masoero and Ruzza for prior monomial-reduction results, and Grosu and Grosu, Durán, and Wu and Zhang for Hermite results. The Umemura simplicity theorem makes no priority claim in view of Masuda’s 2025 work. The formalization does not assert general Hermite-Wronskian simplicity or global root-block geometry.
