module
public import LaguerreVertexNonzero
public import LaguerreNormalization
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

theorem deformedLaguerre_coeff (d D j q : ℕ) :
    (deformedLaguerre d D j).coeff q =
      if q≤d then deformationCoefficient D j q else 0 := by
  unfold deformedLaguerre
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow, mul_ite,mul_one,mul_zero]
  by_cases h : q≤d
  · rw [if_pos h, Finset.sum_eq_single q]
    · simp
    · intro b hb hn
      simp [hn,Ne.symm hn]
    · intro hq
      exact (hq (Finset.mem_range.mpr (by omega))).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro b hb
    have hn : q≠b := by have := Finset.mem_range.mp hb; omega
    simp [hn,Ne.symm hn]

theorem deformedLaguerre_specialize (d D j : ℕ) (h : D≤d) (δ : ℂ) :
    (deformedLaguerre d D j).map (Polynomial.evalRingHom δ) = laguerre D (δ-j) := by
  ext q
  rw [Polynomial.coeff_map,deformedLaguerre_coeff]
  by_cases hq : q≤d
  · rw [if_pos hq]
    exact deformationCoefficient_eval D j q δ
  · rw [if_neg hq,map_zero,coeff_laguerre,if_neg (by omega : ¬q≤D)]

/-- Exact specialization of the bivariate Wronskian to the original parameter. -/
theorem deformedWronskian_specialize (m n j : ℕ) (δ : ℂ) :
    (deformedWronskian m n j).map (Polynomial.evalRingHom δ) =
      rectangularWronskian m n (δ-j) := by
  let f : BiPoly→+* ℂ[X] := Polynomial.mapRingHom (Polynomial.evalRingHom δ)
  change f (deformedWronskian m n j)=_
  unfold deformedWronskian rectangularWronskian
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i k
  change ((Polynomial.derivative^[i.val]) (deformedLaguerre (m+n) (m+k.val+1) j)).map (Polynomial.evalRingHom δ) =
    (Polynomial.derivative^[i.val]) (laguerre (m+k.val+1) (δ-j))
  rw [←Polynomial.iterate_derivative_map,deformedLaguerre_specialize _ _ _ (by have := k.isLt; omega)]

theorem deformedWronskian_specialize_T (m n j : ℕ) (δ : ℂ) :
    (deformedWronskian m n j).map (Polynomial.evalRingHom δ) =
      laguerreT m n (δ-j-n) := by
  rw [deformedWronskian_specialize,laguerreT_eq_rectangular]
  congr 1
  ring

end
end LaguerreDiscriminant
