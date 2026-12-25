module
public import LaguerreAnyComplement
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset Matrix
noncomputable section
set_option maxHeartbeats 1000000

theorem hermite_iterate_derivative {d k:ℕ} (hk:k≤d) :
    (Polynomial.derivative^[k]) (probabilistsHermite d)=
      Polynomial.C (d.descFactorial k:ℂ)*probabilistsHermite (d-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih (by omega),Polynomial.derivative_C_mul]
    have he:d-k=(d-(k+1))+1 := by omega
    rw [he,hermite_derivative_step,Nat.descFactorial_succ,Nat.cast_mul,←mul_assoc,←Polynomial.C_mul]
    congr 2
    have hh : ((d-k:ℕ):ℂ)=((d-(k+1):ℕ):ℂ)+1 := by exact_mod_cast he
    rw [hh]
    ring

theorem hermite_iterate_derivative_zero {d k:ℕ} (hk:d<k) :
    (Polynomial.derivative^[k]) (probabilistsHermite d)=0 := by
  rw [show k=(k-d)+d by omega,Function.iterate_add_apply,hermite_iterate_derivative (Nat.le_refl d)]
  rw [Nat.sub_self,probabilistsHermite,mul_one]
  have h:k-d=(k-d-1)+1 := by omega
  rw [h,Function.iterate_succ_apply,Polynomial.derivative_C]
  simp

theorem hermite_derivative_coeff (x:ℂ) (d k:ℕ) :
    ((Polynomial.derivative^[k]) (probabilistsHermite d)).eval x =
      (d.factorial:ℂ)*(if k≤d then hermiteCoeff x (d-k) else 0) := by
  by_cases hk:k≤d
  · rw [if_pos hk,hermite_iterate_derivative hk,Polynomial.eval_mul,Polynomial.eval_C,hermiteCoeff]
    have h := Nat.factorial_mul_descFactorial hk
    have hcast : ((d-k).factorial:ℂ)*(d.descFactorial k:ℂ)=d.factorial := by exact_mod_cast h
    have hc:((d-k).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp
    linear_combination (probabilistsHermite (d-k)).eval x*hcast
  · rw [if_neg hk,hermite_iterate_derivative_zero (by omega)]
    simp

def hermiteDegreeWronskian {n:ℕ} (d:Fin n→ℕ) : ℂ[X] :=
    (wronskianMatrix fun j=>probabilistsHermite (d j)).det

def hermiteNormalizedMatrix {n:ℕ} (x:ℂ) (d:Fin n→ℕ) : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun i j=>if i.val≤d j then hermiteCoeff x (d j-i.val) else 0

def degreeFactor {n:ℕ} (d:Fin n→ℕ) : ℂ := ∏ j:Fin n,((d j).factorial:ℂ)

theorem degreeFactor_ne {n:ℕ} (d:Fin n→ℕ) : degreeFactor d≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _=>by exact_mod_cast Nat.factorial_ne_zero _)

theorem hermite_wronskian_to_normalized {n:ℕ} (x:ℂ) (d:Fin n→ℕ) :
    (hermiteDegreeWronskian d).eval x=(degreeFactor d)*(hermiteNormalizedMatrix x d).det := by
  let B:Matrix (Fin n) (Fin n) ℂ:=diagonal fun j=>((d j).factorial:ℂ)
  have hM : (Polynomial.evalRingHom x).mapMatrix (wronskianMatrix fun j=>probabilistsHermite (d j))=
      hermiteNormalizedMatrix x d*B := by
    apply Matrix.ext
    intro i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Polynomial.coe_evalRingHom,wronskianMatrix,Matrix.of_apply,
      Matrix.mul_diagonal,B,hermiteNormalizedMatrix,hermite_derivative_coeff]
    ring
  unfold hermiteDegreeWronskian
  change (Polynomial.evalRingHom x) _=_
  rw [RingHom.map_det,hM,Matrix.det_mul]
  unfold B degreeFactor
  rw [Matrix.det_diagonal,mul_comm]

theorem hermite_toeplitz_minor {k n:ℕ} (x:ℂ) (E:Fin k ⊕ Fin n ≃ Fin (k+n)) :
    (lowerToeplitz (k+n) (hermiteSeries x)).submatrix
        (fun j:Fin n=>E (Sum.inr j)) (fun i:Fin n=>splitNK k n (Sum.inl i)) =
      (hermiteNormalizedMatrix x (fun j=>(E (Sum.inr j)).val)).transpose := by
  apply Matrix.ext
  intro j i
  simp [lowerToeplitz_apply,splitNK_inl,hermiteSeries,hermiteNormalizedMatrix]

theorem hermite_toeplitz_dual_inverse (N:ℕ) (x:ℂ) :
    lowerToeplitz N (hermiteDualSeries x)*lowerToeplitz N (hermiteSeries x)=1 := by
  rw [lowerToeplitz_mul,mul_comm,hermiteSeries_mul_dual,lowerToeplitz_one]

theorem hermite_toeplitz_dual_det (N:ℕ) (x:ℂ) :
    (lowerToeplitz N (hermiteDualSeries x)).det=1 := by
  apply lowerToeplitz_det
  simp [hermiteDualSeries,hermiteCoeff_zero]

end
end LaguerreDiscriminant
