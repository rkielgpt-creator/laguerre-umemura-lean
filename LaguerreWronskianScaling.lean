module
public import LaguerreSignedRays
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

theorem iterate_derivative_affine {p : ℂ[X]} (a b : ℂ) (k : ℕ) :
    (Polynomial.derivative^[k]) (p.comp (Polynomial.C a+Polynomial.C b*X)) =
      Polynomial.C (b^k)*((Polynomial.derivative^[k]) p).comp (Polynomial.C a+Polynomial.C b*X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Polynomial.derivative_C_mul,Polynomial.derivative_comp]
    simp only [Polynomial.derivative_add,Polynomial.derivative_C,Polynomial.derivative_C_mul,
      Polynomial.derivative_X,mul_one,zero_add,Function.iterate_succ_apply',pow_succ,Polynomial.C_mul]
    ring

def scaledWronskian (m n : ℕ) (ε : ℂ) : ℂ[X] :=
    (wronskianMatrix fun j : Fin n => scaledHermite ε (m+j.val+1)).det

def hermiteWronskian (m n : ℕ) : ℂ[X] :=
    (wronskianMatrix fun j : Fin n => probabilistsHermite (m+j.val+1)).det

def monicColumnFactor (m n : ℕ) : ℂ :=
  ∏ j : Fin n, (-1:ℂ)^(m+j.val+1)*((m+j.val+1).factorial:ℂ)

theorem monicColumnFactor_ne_zero (m n : ℕ) : monicColumnFactor m n≠0 := by
  unfold monicColumnFactor
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero _)

theorem scaledWronskian_zero (m n : ℕ) : scaledWronskian m n 0=hermiteWronskian m n := by
  unfold scaledWronskian hermiteWronskian
  simp only [scaledHermite_zero]

theorem columnDegree_sum (m n : ℕ) :
    (∑ j : Fin n,(m+j.val+1)) = (∑ j : Fin n,j.val)+n*(m+1) := by
  simp only [show (fun j : Fin n=>m+j.val+1)=fun j=>j.val+(m+1) by funext;omega,
    Finset.sum_add_distrib,Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul]
  norm_cast
  ring

/-- Exact scaled rectangular Wronskian, with a positive power of ε and a
constant normalization factor independent of ε. The translation is α=ε⁻². -/
theorem scaledWronskian_identity (m n : ℕ) {ε : ℂ} (he : ε≠0) :
    scaledWronskian m n ε=
      Polynomial.C (ε^(n*(m+1))*monicColumnFactor m n)*
        (laguerreT m n ((ε⁻¹)^2-n)).comp (Polynomial.C ((ε⁻¹)^2)+Polynomial.C ε⁻¹*X) := by
  let α := (ε⁻¹)^2
  let affine : ℂ[X] := Polynomial.C α+Polynomial.C ε⁻¹*X
  let S := wronskianMatrix fun j : Fin n => scaledHermite ε (m+j.val+1)
  let A := Polynomial.compRingHom affine
  let T : Matrix (Fin n) (Fin n) ℂ[X] := A.mapMatrix (wronskianMatrix fun j : Fin n=>laguerre (m+j.val+1) α)
  let L : Matrix (Fin n) (Fin n) ℂ[X] := diagonal (fun i => Polynomial.C (ε^i.val))
  let R : Matrix (Fin n) (Fin n) ℂ[X] := diagonal (fun j =>
    Polynomial.C (ε^(m+j.val+1)*((-1:ℂ)^(m+j.val+1)*((m+j.val+1).factorial:ℂ))))
  have hS : L*S=T*R := by
    apply Matrix.ext
    intro i j
    simp only [L,S,T,R,Matrix.diagonal_mul,Matrix.mul_diagonal,wronskianMatrix,Matrix.of_apply,
      RingHom.mapMatrix_apply,Matrix.map_apply,A,Polynomial.coe_compRingHom_apply]
    rw [monicLaguerre_scaled_identity he,monicLaguerre,Polynomial.mul_comp,Polynomial.C_comp,
      Polynomial.iterate_derivative_C_mul,Polynomial.iterate_derivative_C_mul,iterate_derivative_affine]
    simp only [←mul_assoc,←Polynomial.C_mul]
    have hε : ε^i.val*(ε^(m+j.val+1)*((-1:ℂ)^(m+j.val+1)*((m+j.val+1).factorial:ℂ))*ε⁻¹^i.val)=
        ε^(m+j.val+1)*((-1:ℂ)^(m+j.val+1)*((m+j.val+1).factorial:ℂ)) := by
      rw [show ε^i.val*(ε^(m+j.val+1)*((-1:ℂ)^(m+j.val+1)*((m+j.val+1).factorial:ℂ))*ε⁻¹^i.val)=
        (ε^i.val*ε⁻¹^i.val)*(ε^(m+j.val+1)*((-1:ℂ)^(m+j.val+1)*((m+j.val+1).factorial:ℂ))) by ring,
        ←mul_pow,mul_inv_cancel₀ he,one_pow,one_mul]
    rw [show ε^i.val*ε^(m+j.val+1)*(-1:ℂ)^(m+j.val+1)*((m+j.val+1).factorial:ℂ)*ε⁻¹^i.val=
      ε^i.val*(ε^(m+j.val+1)*((-1:ℂ)^(m+j.val+1)*((m+j.val+1).factorial:ℂ))*ε⁻¹^i.val) by ring,hε]
    change Polynomial.C _ * ((Polynomial.derivative^[i.val]) (laguerre (m+j.val+1) α)).comp affine = _
    simp only [mul_assoc]
    ring
  have hdet := congrArg Matrix.det hS
  rw [Matrix.det_mul,Matrix.det_mul] at hdet
  have hL : L.det=Polynomial.C (ε^(∑ i : Fin n,i.val)) := by
    unfold L
    rw [Matrix.det_diagonal,←map_prod,Finset.prod_pow_eq_pow_sum]
  have hR : R.det=Polynomial.C (ε^(∑ j : Fin n,(m+j.val+1))*monicColumnFactor m n) := by
    unfold R monicColumnFactor
    rw [Matrix.det_diagonal,←map_prod,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
  have hT : T.det=(laguerreT m n (α-n)).comp affine := by
    unfold T
    rw [←RingHom.map_det]
    change (rectangularWronskian m n α).comp affine=_
    rw [laguerreT_eq_rectangular,sub_add_cancel]
  rw [hL,hR,hT,columnDegree_sum,pow_add] at hdet
  have hc : Polynomial.C (ε^(∑ i : Fin n,i.val))≠0 := by simp [he]
  apply mul_left_cancel₀ hc
  change Polynomial.C (ε^(∑ i : Fin n,i.val))*S.det = Polynomial.C (ε^(∑ i : Fin n,i.val))*(Polynomial.C (ε^(n*(m+1))*monicColumnFactor m n)*(laguerreT m n (α-n)).comp affine)
  rw [hdet]
  simp only [←mul_assoc,←Polynomial.C_mul]
  ring

end
end LaguerreDiscriminant
