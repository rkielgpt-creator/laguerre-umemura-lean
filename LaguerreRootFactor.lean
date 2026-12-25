module
public import LaguerreNewtonMin
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset
noncomputable section

/-- The final algebraic reconstruction of a complex polynomial from its
leading coefficient and its exact root multiplicities in a finite set.
Applied to the parameter discriminant, this is the factorization step in
the last paragraph of Section 4; the analytic multiplicity calculation and
the Hermite prefactor are separate obligations. -/
theorem eq_factors_of_exact_roots (p : ℂ[X]) (hp : p≠0) (s : Finset ℂ) (m : ℂ→ℕ)
    (hroots : ∀ x, x∈p.roots → x∈s)
    (hm : ∀ x∈s, p.rootMultiplicity x=m x) :
    p=Polynomial.C p.leadingCoeff * ∏ x∈s,(X-Polynomial.C x)^(m x) := by
  classical
  have hs : p.roots = ∑ x∈s, Multiset.replicate (m x) x := by
    apply Multiset.ext.mpr
    intro x
    rw [Polynomial.count_roots]
    have hsum : Multiset.count x (∑ a∈s, Multiset.replicate (m a) a)=
        ∑ a∈s, Multiset.count x (Multiset.replicate (m a) a) := by
      exact map_sum (Multiset.countAddMonoidHom x) _ _
    rw [hsum]
    simp only [Multiset.count_replicate]
    by_cases hx : x∈s
    · rw [Finset.sum_eq_single x]
      · simp [hm x hx]
      · intro b hb hbx
        simp [hbx]
      · simp [hx]
    · have hn : x∉p.roots := fun hh => hx (hroots x hh)
      have hzero : p.rootMultiplicity x=0 := by
        rw [← Polynomial.count_roots]
        exact Multiset.count_eq_zero_of_notMem hn
      rw [hzero]
      symm
      apply sum_eq_zero
      intro b hb
      have hne : b≠x := fun he => hx (he ▸ hb)
      simp [hne]
  have hsplit : p.Splits := IsAlgClosed.splits p
  conv_lhs => rw [hsplit.eq_prod_roots,hs]
  congr 1
  clear hroots hm hs
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.prod_insert ha,Multiset.map_add,Multiset.prod_add,Multiset.map_replicate,Multiset.prod_replicate]
    rw [ih]

end
end LaguerreDiscriminant
