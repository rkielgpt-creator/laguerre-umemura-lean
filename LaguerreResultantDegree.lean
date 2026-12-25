module
public import LaguerreResultantBi
public import Mathlib.Algebra.Polynomial.Reverse
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section

theorem reverse_eval_reciprocal (p : ℂ[X]) {x : ℂ} (hx : x≠0) :
    p.reverse.eval x=x^p.natDegree*p.eval x⁻¹ := by
  letI := invertibleOfNonzero (inv_ne_zero hx)
  have h := Polynomial.eval₂_reverse_mul_pow (RingHom.id ℂ) x⁻¹ p
  simp only [Polynomial.eval₂_id,invOf_eq_inv,inv_inv] at h
  rw [inv_pow] at h
  calc
    _ = p.reverse.eval x*((x^p.natDegree)⁻¹*x^p.natDegree) := by rw [inv_mul_cancel₀ (pow_ne_zero _ hx),mul_one]
    _ = p.eval x⁻¹ * x^p.natDegree := by rw [←mul_assoc,h]
    _ = _ := by ring

/-- An exact reciprocal-polynomial identity bounds the degree without
appealing to informal asymptotic growth. -/
theorem reciprocal_resultant_degree (B D : ℂ[X]) (E : ℕ) (c : ℂ) (hc : c≠0)
    (h : ∀ ε : ℂ, ε≠0 → B.eval ε=c*ε^E*D.eval ((ε⁻¹)^2)) :
    2*D.natDegree ≤ E := by
  by_cases hd : D=0
  · simp [hd]
  let R : ℂ[X] := Polynomial.C c*(D.reverse.comp (X^2))
  have hR0 : R.coeff 0≠0 := by
    unfold R
    rw [Polynomial.coeff_C_mul,Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp,
      Polynomial.eval_pow,Polynomial.eval_X,zero_pow (by norm_num : 2≠0),←Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_zero_reverse]
    exact mul_ne_zero hc (Polynomial.leadingCoeff_ne_zero.mpr hd)
  have hRn : R≠0 := by intro he; rw [he,Polynomial.coeff_zero] at hR0; exact hR0 rfl
  have heq : (X:ℂ[X])^(2*D.natDegree)*B=(X:ℂ[X])^E*R := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply ((Set.finite_singleton (0:ℂ)).infinite_compl).mono
    intro ε hε
    have hε' : ε≠0 := by simpa using hε
    simp only [Set.mem_setOf_eq,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X]
    rw [h ε hε']
    unfold R
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,
      reverse_eval_reciprocal D (pow_ne_zero 2 hε'),←pow_mul,inv_pow]
    ring
  have hBn : B≠0 := by
    intro hz
    rw [hz,mul_zero] at heq
    exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hRn heq.symm
  have ht := congrArg Polynomial.natTrailingDegree heq
  rw [Polynomial.natTrailingDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hBn,
    Polynomial.natTrailingDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hRn,
    Polynomial.natTrailingDegree_X_pow,Polynomial.natTrailingDegree_X_pow,
    Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hR0),add_zero] at ht
  omega

/-- The actual resultant as a polynomial in α has at most the degree
predicted by the published discriminant formula. -/
theorem laguerreResultantBi_degree_bound (m n : ℕ) :
    2*(laguerreResultantBi m n).natDegree ≤ (n*(m+1))*(n*(m+1)-1) := by
  exact reciprocal_resultant_degree (scaledResultantBi m n) (laguerreResultantBi m n) _
    _ (pow_ne_zero _ (monicColumnFactor_ne_zero m n)) (fun ε he=>scaledResultantBi_identity m n he)

end
end LaguerreDiscriminant
