module
public import LaguerreGenerating
public import Mathlib.LinearAlgebra.Matrix.Block
@[expose] public section
namespace LaguerreDiscriminant
open Matrix Finset
noncomputable section

variable {R : Type*} [CommRing R]

def lowerToeplitz (N : ℕ) (f : PowerSeries R) : Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j => if j.val ≤ i.val then PowerSeries.coeff (i.val-j.val) f else 0

theorem lowerToeplitz_apply (N : ℕ) (f : PowerSeries R) (i j : Fin N) :
    lowerToeplitz N f i j = if j.val ≤ i.val then PowerSeries.coeff (i.val-j.val) f else 0 := rfl

theorem lowerToeplitz_one (N : ℕ) :
    lowerToeplitz N (1:PowerSeries R) = 1 := by
  apply Matrix.ext
  intro i j
  rw [lowerToeplitz_apply,Matrix.one_apply,PowerSeries.coeff_one]
  by_cases h : j.val ≤ i.val
  · rw [if_pos h]
    by_cases he : i=j
    · simp [he]
    · have hh : i.val≠j.val := by intro hh; exact he (Fin.ext hh)
      simp [he,show i.val-j.val≠0 by omega,Ne.symm he]
  · have he : i≠j := by intro he; subst j; omega
    simp [h,he,Ne.symm he]

theorem lowerToeplitz_mul (N : ℕ) (f g : PowerSeries R) :
    lowerToeplitz N f * lowerToeplitz N g = lowerToeplitz N (f*g) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply,lowerToeplitz_apply]
  rw [Fin.sum_univ_eq_sum_range
    (fun a : ℕ => (if a ≤ i.val then PowerSeries.coeff (i.val-a) f else 0) *
      (if j.val ≤ a then PowerSeries.coeff (a-j.val) g else 0))]
  by_cases h : j.val ≤ i.val
  · rw [if_pos h]
    rw [←Finset.sum_subset (show Finset.Ico j.val (i.val+1) ⊆ Finset.range N by
      intro a ha; have hh := Finset.mem_Ico.mp ha; exact Finset.mem_range.mpr (by omega)) (by
        intro a ha hn
        have hnot : ¬j.val ≤ a ∨ ¬a ≤ i.val := by
          by_contra hh
          simp only [not_or,not_not] at hh
          exact hn (Finset.mem_Ico.mpr (by omega))
        rcases hnot with hh|hh <;> simp [hh])]
    rw [Finset.sum_Ico_eq_sum_range]
    have he : i.val+1-j.val=i.val-j.val+1 := by omega
    rw [he,mul_comm f g,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro a ha
    have hlt := Finset.mem_range.mp ha
    rw [if_pos (by omega : j.val+a ≤ i.val),if_pos (by omega : j.val ≤ j.val+a),
      show j.val+a-j.val=a by omega,show i.val-(j.val+a)=i.val-j.val-a by omega,mul_comm]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro a ha
    by_cases hh : a ≤ i.val
    · simp [show ¬j.val ≤ a by omega]
    · simp [hh]

theorem lowerToeplitz_det (N : ℕ) (f : PowerSeries R) (h : PowerSeries.coeff 0 f=1) :
    (lowerToeplitz N f).det=1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [lowerToeplitz_apply,h]
  · intro i j hij
    rw [lowerToeplitz_apply,if_neg]
    exact not_le.mpr hij

theorem laguerreToeplitz_inverse (N : ℕ) (a z : ℂ) :
    lowerToeplitz N (laguerreSeries a z) * lowerToeplitz N (laguerreSeries (-a) (-z)) = 1 := by
  rw [lowerToeplitz_mul,laguerreSeries_mul_neg,lowerToeplitz_one]

end
end LaguerreDiscriminant
