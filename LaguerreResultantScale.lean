module
public import LaguerreWronskianScaling
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

theorem derivative_scaleRoots_eq (p : ℂ[X]) (ε : ℂ) :
    (p.scaleRoots ε).derivative = p.derivative.scaleRoots ε := by
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_derivative,Polynomial.coeff_scaleRoots,Polynomial.coeff_scaleRoots,
    Polynomial.coeff_derivative,Polynomial.natDegree_derivative]
  rw [show p.natDegree-(k+1)=p.natDegree-1-k by omega]
  ring

theorem derivative_taylor_eq (p : ℂ[X]) (α : ℂ) :
    (p.taylor α).derivative=p.derivative.taylor α := by
  simp [Polynomial.taylor_apply,Polynomial.derivative_comp]

theorem scaleRoots_eq_affine (p : ℂ[X]) {ε : ℂ} (he : ε≠0) (α : ℂ) :
    ((p.taylor α).scaleRoots ε)=
      Polynomial.C (ε^p.natDegree)*p.comp (Polynomial.C α+Polynomial.C ε⁻¹*X) := by
  apply Polynomial.funext
  intro x
  have h := Polynomial.scaleRoots_eval_mul (p.taylor α) (x/ε) ε
  rw [show ε*(x/ε)=x by field_simp,Polynomial.natDegree_taylor,Polynomial.taylor_eval] at h
  rw [h,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_C,Polynomial.eval_X]
  congr 2
  ring

def derivativeResultant (p : ℂ[X]) : ℂ :=
    p.resultant p.derivative p.natDegree (p.natDegree-1)

theorem derivativeResultant_taylor (p : ℂ[X]) (α : ℂ) :
    derivativeResultant (p.taylor α)=derivativeResultant p := by
  unfold derivativeResultant
  rw [derivative_taylor_eq,Polynomial.natDegree_taylor]
  have h := Polynomial.resultant_taylor p p.derivative α
  rw [Polynomial.natDegree_taylor,Polynomial.natDegree_taylor,Polynomial.natDegree_derivative] at h
  exact h

theorem derivativeResultant_scaleRoots (p : ℂ[X]) (ε : ℂ) :
    derivativeResultant (p.scaleRoots ε)=ε^(p.natDegree*(p.natDegree-1))*derivativeResultant p := by
  unfold derivativeResultant
  rw [derivative_scaleRoots_eq,Polynomial.natDegree_scaleRoots]
  have h := Polynomial.resultant_scaleRoots p p.derivative ε
  rw [Polynomial.natDegree_scaleRoots,Polynomial.natDegree_scaleRoots,Polynomial.natDegree_derivative] at h
  exact h

theorem derivativeResultant_C_mul (p : ℂ[X]) {c : ℂ} (hc : c≠0) :
    derivativeResultant (Polynomial.C c*p)=
      c^(p.natDegree+(p.natDegree-1))*derivativeResultant p := by
  unfold derivativeResultant
  rw [Polynomial.natDegree_C_mul hc,Polynomial.derivative_C_mul,
    Polynomial.resultant_C_mul_left,Polynomial.resultant_C_mul_right,pow_add]
  ring

theorem scaledWronskian_as_scaleRoots (m n : ℕ) {ε : ℂ} (he : ε≠0) :
    scaledWronskian m n ε = Polynomial.C (monicColumnFactor m n)*
      (((laguerreT m n ((ε⁻¹)^2-n)).taylor ((ε⁻¹)^2)).scaleRoots ε) := by
  rw [scaledWronskian_identity m n he,scaleRoots_eq_affine _ he,laguerreT_degree,
    Polynomial.C_mul]
  ring

theorem scaledWronskian_degree (m n : ℕ) {ε : ℂ} (he : ε≠0) :
    (scaledWronskian m n ε).natDegree=n*(m+1) := by
  rw [scaledWronskian_as_scaleRoots m n he,Polynomial.natDegree_C_mul (monicColumnFactor_ne_zero m n),
    Polynomial.natDegree_scaleRoots,Polynomial.natDegree_taylor,laguerreT_degree]

theorem scaledWronskian_resultant (m n : ℕ) {ε : ℂ} (he : ε≠0) :
    derivativeResultant (scaledWronskian m n ε) =
      (monicColumnFactor m n)^(n*(m+1)+(n*(m+1)-1))*
      ε^((n*(m+1))*(n*(m+1)-1))*
      derivativeResultant (laguerreT m n ((ε⁻¹)^2-n)) := by
  rw [scaledWronskian_as_scaleRoots m n he,derivativeResultant_C_mul _ (monicColumnFactor_ne_zero m n),
    Polynomial.natDegree_scaleRoots,Polynomial.natDegree_taylor,derivativeResultant_scaleRoots,
    Polynomial.natDegree_taylor,laguerreT_degree,derivativeResultant_taylor]
  ring

end
end LaguerreDiscriminant
