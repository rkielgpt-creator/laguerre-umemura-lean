module
public import PascalMinor
public import Mathlib.Algebra.Polynomial.FieldDivision
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

theorem genBinom_eq_asc (a : ℂ) (r : ℕ) :
    genBinom a r=(ascPochhammer ℂ r).eval (a-r+1)/(r.factorial:ℂ) := by
  unfold genBinom
  rw [← descPochhammer_eval_eq_prod_range,descPochhammer_eval_eq_ascPochhammer]

theorem asc_eval_add (a : ℂ) (u v : ℕ) :
    (ascPochhammer ℂ (u+v)).eval a =
      (ascPochhammer ℂ u).eval a*(ascPochhammer ℂ v).eval (a+u) := by
  rw [← ascPochhammer_mul ℂ u v,eval_mul,eval_comp]
  simp

/-- In the deformation α=δ−j, the exact Laguerre coefficient polynomial in δ. -/
def deformationCoefficient (D j q : ℕ) : ℂ[X] :=
  if q≤D then Polynomial.C ((-1:ℂ)^q/((q.factorial:ℂ)*((D-q).factorial:ℂ))) *
    (ascPochhammer ℂ (D-q)).comp (X+Polynomial.C ((q:ℂ)-j+1))
  else 0

theorem deformationCoefficient_eval (D j q : ℕ) (δ : ℂ) :
    (deformationCoefficient D j q).eval δ = (laguerre D (δ-j)).coeff q := by
  unfold deformationCoefficient
  rw [coeff_laguerre]
  by_cases hq : q≤D
  · rw [if_pos hq,if_pos hq,eval_mul,eval_C,eval_comp,eval_add,eval_X,eval_C,genBinom_eq_asc]
    rw [show δ-j+D-(D-q:ℕ)+1=δ+(q:ℂ)-j+1 by push_cast [Nat.cast_sub hq]; ring]
    rw [show δ+((q:ℂ)-j+1)=δ+q-j+1 by ring]
    ring
  · simp [hq]

def positiveFactor (D j : ℕ) : ℂ[X] :=
    (ascPochhammer ℂ (D-j)).comp (X+1)
def negativeFactor (j q : ℕ) : ℂ[X] :=
    (ascPochhammer ℂ (j-q)).comp (X+Polynomial.C ((q:ℂ)-j+1))
def entryScalar (D q : ℕ) : ℂ :=
  if q≤D then (-1:ℂ)^q/((q.factorial:ℂ)*((D-q).factorial:ℂ)) else 0

/-- Exact polynomial replacement for the gamma-ratio calculation (3.8).
The column denominator is multiplied through, including at singular δ. -/
theorem coefficient_factorization (D j q : ℕ) (hj : j≤D) :
    deformationCoefficient D j q * positiveFactor q j =
      positiveFactor D j * negativeFactor j q * Polynomial.C (entryScalar D q) := by
  apply Polynomial.funext
  intro δ
  unfold deformationCoefficient positiveFactor negativeFactor entryScalar
  by_cases hq : q≤D
  · simp only [if_pos hq,eval_mul,eval_C,eval_comp,eval_add,eval_X,eval_one]
    by_cases hjq : j≤q
    · rw [Nat.sub_eq_zero_of_le hjq,ascPochhammer_zero,eval_one,mul_one]
      have hh := asc_eval_add (δ+1) (q-j) (D-q)
      rw [show q-j+(D-q)=D-j by omega,
        show δ+1+(q-j:ℕ)=δ+((q:ℂ)-j+1) by push_cast [Nat.cast_sub hjq];ring] at hh
      rw [hh]
      ring
    · have hqj : q≤j := by omega
      rw [Nat.sub_eq_zero_of_le hqj,ascPochhammer_zero,eval_one,mul_one]
      have hh := asc_eval_add (δ+((q:ℂ)-j+1)) (j-q) (D-j)
      rw [show j-q+(D-j)=D-q by omega,
        show δ+((q:ℂ)-j+1)+(j-q:ℕ)=δ+1 by push_cast [Nat.cast_sub hqj];ring] at hh
      rw [hh]
      ring
  · simp [hq]

end
end LaguerreDiscriminant
