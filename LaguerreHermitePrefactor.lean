module
public import LaguerreSaturation
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section
set_option maxHeartbeats 1000000

theorem laguerreResultant_exact_degree (m n:ℕ) (hn:0<n) :
    2*(laguerreResultantBi m n).natDegree = (n*(m+1))*(n*(m+1)-1) := by
  have hD := laguerreResultantBi_ne_zero m n hn
  have hc : (laguerreResultantBi m n).leadingCoeff≠0 := Polynomial.leadingCoeff_ne_zero.mpr hD
  have hd : (laguerreResultantBi m n).natDegree=(exceptionalProduct m n).natDegree := by
    conv_lhs => rw [laguerre_discriminant_factorization m n hn,Polynomial.natDegree_C_mul hc]
  rw [hd,exceptionalProduct_degree,exceptionalOrder_sum m n hn]

theorem scaledResultant_reciprocal_identity (m n:ℕ) (hn:0<n) :
    scaledResultantBi m n =
      Polynomial.C ((monicColumnFactor m n)^(n*(m+1)+(n*(m+1)-1)))*
        ((laguerreResultantBi m n).reverse.comp (X^2)) := by
  apply Polynomial.eq_of_infinite_eval_eq
  apply ((Set.finite_singleton (0:ℂ)).infinite_compl).mono
  intro ε hε
  have hε' : ε≠0 := by simpa using hε
  simp only [Set.mem_setOf_eq,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X]
  rw [scaledResultantBi_identity m n hε',reverse_eval_reciprocal _ (pow_ne_zero 2 hε'),←pow_mul,
    laguerreResultant_exact_degree m n hn,inv_pow]
  ring

theorem scaledResultant_zero_hermite (m n:ℕ) :
    (scaledResultantBi m n).eval 0 =
      (hermiteWronskian m n).resultant (hermiteWronskian m n).derivative (n*(m+1)) (n*(m+1)-1) := by
  unfold scaledResultantBi
  change (Polynomial.evalRingHom 0) _=_
  rw [←Polynomial.resultant_map_map,←Polynomial.derivative_map,scaledWronskianBi_specialize,scaledWronskian_zero]

theorem laguerre_hermite_prefactor (m n:ℕ) (hn:0<n) :
    (laguerreResultantBi m n).leadingCoeff =
      (hermiteWronskian m n).resultant (hermiteWronskian m n).derivative (n*(m+1)) (n*(m+1)-1) /
        ((monicColumnFactor m n)^(n*(m+1)+(n*(m+1)-1))) := by
  have h := congrArg (fun p:ℂ[X] => p.eval 0) (scaledResultant_reciprocal_identity m n hn)
  rw [scaledResultant_zero_hermite] at h
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,
    zero_pow (by norm_num : 2≠0),←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_zero_reverse] at h
  have hc := pow_ne_zero (n*(m+1)+(n*(m+1)-1)) (monicColumnFactor_ne_zero m n)
  apply (eq_div_iff hc).mpr
  rw [h]
  ring

end
end LaguerreDiscriminant
