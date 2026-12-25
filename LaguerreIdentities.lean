module
public import WronskianLeading
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset
noncomputable section

theorem genBinom_succ (a : ℂ) (r : ℕ) :
    genBinom a (r+1)=genBinom a r*(a-r)/(r+1) := by
  unfold genBinom
  rw [prod_range_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp <;> ring

/-- Generalized Pascal identity, without a nonintegrality premise. -/
theorem genBinom_pascal (a : ℂ) (r : ℕ) :
    genBinom (a+1) (r+1)=genBinom a (r+1)+genBinom a r := by
  induction r with
  | zero => simp [genBinom_succ]
  | succ r ih =>
    rw [genBinom_succ (a+1),genBinom_succ a,ih]
    have h := genBinom_succ a r
    rw [show genBinom a (r+1)=genBinom a r*(a-r)/(r+1) from h]
    push_cast
    have h1 : (r:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero r
    have h2 : (r:ℂ)+1+1≠0 := by exact_mod_cast Nat.succ_ne_zero (r+1)
    have h2' : (2:ℂ)+r≠0 := by exact_mod_cast (show 2+r≠0 by omega)
    field_simp [h1,h2,h2'] <;> ring

/-- The classical derivative rule, for every degree and complex parameter. -/
theorem laguerre_derivative_succ (D : ℕ) (α : ℂ) :
    (laguerre (D+1) α).derivative= -laguerre D (α+1) := by
  ext q
  rw [Polynomial.coeff_derivative,Polynomial.coeff_neg,coeff_laguerre,coeff_laguerre]
  by_cases hq : q≤D
  · rw [if_pos hq,if_pos (by omega : q+1≤D+1)]
    rw [show D+1-(q+1)=D-q by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    push_cast
    rw [show α+(D+1)=α+1+D by ring]
    have hh : (q:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero q
    have hf : (q.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero q
    field_simp <;> ring
  · rw [if_neg hq,if_neg (by omega : ¬q+1≤D+1)]
    simp

/-- Shift one unit down in the Laguerre parameter. -/
theorem laguerre_param_shift (D : ℕ) (α : ℂ) :
    laguerre (D+1) (α-1)=laguerre (D+1) α-laguerre D α := by
  ext q
  rw [Polynomial.coeff_sub,coeff_laguerre,coeff_laguerre,coeff_laguerre]
  by_cases hq : q≤D
  · rw [if_pos hq,if_pos (by omega : q≤D+1),if_pos (by omega : q≤D+1)]
    have hb := genBinom_pascal (α+D) (D-q)
    push_cast
    rw [show α-1+(D+1)=α+D by push_cast; ring,
      show α+(D+1)=α+D+1 by push_cast; ring,
      show D+1-q=(D-q)+1 by omega,hb]
    ring
  · by_cases he : q=D+1
    · subst q
      simp [coeff_laguerre]
    · have hh : ¬q≤D+1 := by omega
      simp [hq,hh]

theorem laguerre_iterated_derivative (D k : ℕ) (α : ℂ) (hk : k≤D) :
    (Polynomial.derivative^[k]) (laguerre D α)=
      Polynomial.C ((-1:ℂ)^k)*laguerre (D-k) (α+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih (by omega)]
    rw [Polynomial.derivative_C_mul]
    have hD : D-k=(D-(k+1))+1 := by omega
    rw [hD,laguerre_derivative_succ]
    simp [pow_succ,Nat.cast_succ,add_assoc,Polynomial.C_mul,mul_assoc]

/-- Hankel determinant from equation (1.1). -/
def laguerreT (m n : ℕ) (μ : ℂ) : ℂ[X] :=
    Matrix.det (Matrix.of fun i j : Fin n => (Polynomial.derivative^[i.val+j.val])
      (laguerre (m+n) (μ+1)))

theorem laguerreT_eq_wronskian_of_derivatives (m n : ℕ) (μ : ℂ) :
    laguerreT m n μ=
      (wronskianMatrix fun j : Fin n => (Polynomial.derivative^[j.val]) (laguerre (m+n) (μ+1))).det := by
  unfold laguerreT wronskianMatrix
  congr 1
  apply Matrix.ext
  intro i j
  exact Function.iterate_add_apply _ _ _ _

end
end LaguerreDiscriminant
