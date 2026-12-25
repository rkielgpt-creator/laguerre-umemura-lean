module
public import LaguerreSecondRegime
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset
noncomputable section

def edgeRescaled (P : BiPoly) (h L : ℕ) (t w : ℂ) : ℂ :=
  ∑ e∈P.support, ∑ r∈(P.coeff e).support,
    ((P.coeff e).coeff r)*t^(e+h*r-L)*w^e

theorem biEval_support (P : BiPoly) (δ z : ℂ) :
    (P.map (Polynomial.evalRingHom δ)).eval z =
      ∑ e∈P.support,∑ r∈(P.coeff e).support,((P.coeff e).coeff r)*δ^r*z^e := by
  rw [Polynomial.eval_map,Polynomial.eval₂_eq_sum]
  unfold Polynomial.sum
  apply Finset.sum_congr rfl
  intro e he
  change (P.coeff e).eval δ*z^e = _
  rw [Polynomial.eval_eq_sum]
  unfold Polynomial.sum
  rw [Finset.sum_mul]

theorem edgeRescaled_identity (P : BiPoly) (h L : ℕ)
    (hb : ∀ e∈P.support, ∀ r∈(P.coeff e).support, L ≤ e+h*r) (t w : ℂ) :
    (P.map (Polynomial.evalRingHom (t^h))).eval (t*w) = t^L*edgeRescaled P h L t w := by
  rw [biEval_support,edgeRescaled,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [mul_pow,←pow_mul]
  have hh := hb e he r hr
  have hex : L+(e+h*r-L)=h*r+e := by omega
  calc
    _ = ((P.coeff e).coeff r)*t^(h*r+e)*w^e := by rw [pow_add]; ring
    _ = _ := by rw [←hex,pow_add]; ring

theorem edgeRescaled_zero (P : BiPoly) (h L e0 e1 r0 r1 : ℕ)
    (hb : ∀ e∈P.support, ∀ r∈(P.coeff e).support, L ≤ e+h*r)
    (hne : e0≠e1)
    (he0 : e0+h*r0=L) (he1 : e1+h*r1=L)
    (hc0 : ((P.coeff e0).coeff r0)≠0) (hc1 : ((P.coeff e1).coeff r1)≠0)
    (hs : ∀ e∈P.support, ∀ r∈(P.coeff e).support,
      e+h*r=L → (e=e0 ∧ r=r0) ∨ (e=e1 ∧ r=r1)) (w : ℂ) :
    edgeRescaled P h L 0 w = ((P.coeff e0).coeff r0)*w^e0 +
      ((P.coeff e1).coeff r1)*w^e1 := by
  classical
  have hs0 : r0∈(P.coeff e0).support := Polynomial.mem_support_iff.mpr hc0
  have hs1 : r1∈(P.coeff e1).support := Polynomial.mem_support_iff.mpr hc1
  have hp0 : e0∈P.support := Polynomial.mem_support_iff.mpr (by intro he; rw [he,Polynomial.coeff_zero] at hc0; exact hc0 rfl)
  have hp1 : e1∈P.support := Polynomial.mem_support_iff.mpr (by intro he; rw [he,Polynomial.coeff_zero] at hc1; exact hc1 rfl)
  rw [edgeRescaled]
  have houter : ∀ e∈P.support, (∑ r∈(P.coeff e).support,
      ((P.coeff e).coeff r)*(0:ℂ)^(e+h*r-L)*w^e) =
        if e=e0 then ((P.coeff e0).coeff r0)*w^e0
        else if e=e1 then ((P.coeff e1).coeff r1)*w^e1 else 0 := by
    intro e he
    by_cases hh0 : e=e0
    · subst e
      rw [if_pos rfl,Finset.sum_eq_single r0]
      · simp [he0]
      · intro b hb' hbn
        have ht : L<e0+h*b := by
          have hge := hb e0 he b hb'
          by_contra hnot
          have h := hs e0 he b hb' (by omega)
          rcases h with h|h
          · exact hbn h.2
          · exact hne h.1
        simp [pow_ne_zero,show e0+h*b-L≠0 by omega]
      · intro h; exact (h hs0).elim
    · rw [if_neg hh0]
      by_cases hh1 : e=e1
      · subst e
        rw [if_pos rfl,Finset.sum_eq_single r1]
        · simp [he1]
        · intro b hb' hbn
          have ht : L<e1+h*b := by
            have hge := hb e1 he b hb'
            by_contra hnot
            have h := hs e1 he b hb' (by omega)
            rcases h with h|h
            · exact hh0 h.1
            · exact hbn h.2
          simp [show e1+h*b-L≠0 by omega]
        · intro h; exact (h hs1).elim
      · rw [if_neg hh1]
        apply Finset.sum_eq_zero
        intro b hb'
        have ht : L<e+h*b := by
          have hge := hb e he b hb'
          by_contra hnot
          rcases hs e he b hb' (by omega) with h|h
          · exact hh0 h.1
          · exact hh1 h.1
        simp [show e+h*b-L≠0 by omega]
  rw [Finset.sum_congr rfl houter]
  rw [←Finset.sum_erase_add _ _ hp0]
  simp only [ite_true]
  rw [Finset.sum_eq_single e1]
  · simp [hne,Ne.symm hne,add_comm]
  · intro b hb hbn
    have h0 : b≠e0 := (Finset.mem_erase.mp hb).1
    simp [h0,hbn]
  · intro h
    exact (h (Finset.mem_erase.mpr ⟨Ne.symm hne,hp1⟩)).elim

theorem edgeRescaled_contDiff (P : BiPoly) (h L : ℕ) :
    ContDiff ℂ 1 (fun u : ℂ × ℂ => edgeRescaled P h L u.1 u.2) := by
  unfold edgeRescaled
  apply ContDiff.sum
  intro e he
  apply ContDiff.sum
  intro r hr
  exact (contDiff_const.mul (contDiff_fst.pow _)).mul (contDiff_snd.pow _)

end
end LaguerreDiscriminant
