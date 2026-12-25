module
public import LaguerreHermiteToeplitz
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset Matrix
noncomputable section
set_option maxHeartbeats 1000000

def directBetaDegrees {k n:ℕ} (E:Fin k ⊕ Fin n ≃ Fin (k+n)) (i:Fin n) : ℕ := (E (Sum.inr i)).val

def dualBetaDegrees {k n:ℕ} (E:Fin k ⊕ Fin n ≃ Fin (k+n)) (i:Fin k) : ℕ := k+n-1-(E (Sum.inl i)).val

def dualMinor {k n:ℕ} (x:ℂ) (E:Fin k ⊕ Fin n ≃ Fin (k+n)) : Matrix (Fin k) (Fin k) ℂ :=
    (lowerToeplitz (k+n) (hermiteDualSeries x)).submatrix
      (fun i=>splitNK k n (Sum.inr i)) (fun j=>E (Sum.inl j))

def directSign {k n:ℕ} (E:Fin k ⊕ Fin n ≃ Fin (k+n)) : ℂ :=
    ((Equiv.Perm.sign (((Equiv.sumComm (Fin n) (Fin k)).trans E).trans (splitNK k n).symm):ℤ):ℂ)

def reverseSign (k:ℕ) : ℂ := ((Equiv.Perm.sign (@Fin.revPerm k):ℤ):ℂ)

def phaseFactor {n:ℕ} (d:Fin n→ℕ) : ℂ := ∏ j:Fin n,Complex.I^(d j)

theorem directSign_ne {k n:ℕ} (E:Fin k ⊕ Fin n ≃ Fin (k+n)) : directSign E≠0 := by
  unfold directSign
  exact_mod_cast (Units.ne_zero (Equiv.Perm.sign (((Equiv.sumComm (Fin n) (Fin k)).trans E).trans (splitNK k n).symm)))

theorem reverseSign_ne (k:ℕ) : reverseSign k≠0 := by
  unfold reverseSign
  exact_mod_cast (Units.ne_zero (Equiv.Perm.sign (@Fin.revPerm k)))

theorem phaseFactor_ne {n:ℕ} (d:Fin n→ℕ) : phaseFactor d≠0 :=
  Finset.prod_ne_zero_iff.mpr (fun _ _=>pow_ne_zero _ Complex.I_ne_zero)

theorem dualMinor_phase_relation {k n:ℕ} (x:ℂ) (E:Fin k ⊕ Fin n ≃ Fin (k+n)) :
    phaseFactor (fun i:Fin k=>i.val)*reverseSign k*(dualMinor x E).det=
      (hermiteNormalizedMatrix (Complex.I*x) (dualBetaDegrees E)).det*phaseFactor (dualBetaDegrees E) := by
  let L:Matrix (Fin k) (Fin k) ℂ:=diagonal fun i=>Complex.I^i.val
  let R:Matrix (Fin k) (Fin k) ℂ:=diagonal fun j=>Complex.I^(dualBetaDegrees E j)
  have hM : L*((dualMinor x E).submatrix Fin.revPerm id)=
      hermiteNormalizedMatrix (Complex.I*x) (dualBetaDegrees E)*R := by
    apply Matrix.ext
    intro i j
    simp only [L,R,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.submatrix_apply,Equiv.Perm.coe_one,
      id_eq,hermiteNormalizedMatrix,Matrix.of_apply,Fin.revPerm_apply,dualMinor,lowerToeplitz_apply,
      splitNK_inr,dualBetaDegrees]
    have hrev := Fin.val_rev i
    have hleft := (E (Sum.inl j)).isLt
    have hir := i.isLt
    have he : (E (Sum.inl j)).val≤n+i.rev.val ↔ i.val≤k+n-1-(E (Sum.inl j)).val := by omega
    by_cases h1:(E (Sum.inl j)).val ≤ n+i.rev.val
    · have h2:=he.mp h1
      have hd : n+i.rev.val-(E (Sum.inl j)).val=k+n-1-(E (Sum.inl j)).val-i.val := by omega
      rw [hrev] at h1 hd
      simp only [Fin.val_rev,if_pos h1,if_pos h2,hd,hermiteDualSeries,PowerSeries.coeff_mk]
      rw [←mul_assoc,←pow_add,show i.val+(k+n-1-(E (Sum.inl j)).val-i.val)=k+n-1-(E (Sum.inl j)).val by omega,mul_comm]
      symm
      exact congrArg (fun v:ℂ=>v*Complex.I^(k+n-1-(E (Sum.inl j)).val)) (if_pos h2)
    · have h2:¬i.val≤k+n-1-(E (Sum.inl j)).val:=fun h=>h1 (he.mpr h)
      rw [hrev] at h1
      simp only [Fin.val_rev]
      calc
        _ = Complex.I^i.val*0 := congrArg (fun v:ℂ=>Complex.I^i.val*v) (if_neg h1)
        _ = 0*Complex.I^(k+n-1-(E (Sum.inl j)).val) := by simp
        _ = _ := (congrArg (fun v:ℂ=>v*Complex.I^(k+n-1-(E (Sum.inl j)).val)) (if_neg h2)).symm

  have h := congrArg Matrix.det hM
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_permute] at h
  change L.det*(reverseSign k*(dualMinor x E).det)=_ at h
  unfold L R at h
  rw [Matrix.det_diagonal,Matrix.det_diagonal] at h
  unfold phaseFactor
  rw [mul_assoc]
  exact h

theorem dualMinor_complement {k n:ℕ} (x:ℂ) (E:Fin k ⊕ Fin n ≃ Fin (k+n)) :
    (dualMinor x E).det=directSign E*(hermiteNormalizedMatrix x (directBetaDegrees E)).det := by
  have h := complement_any (lowerToeplitz (k+n) (hermiteSeries x))
    (lowerToeplitz (k+n) (hermiteDualSeries x)) (hermite_toeplitz_dual_inverse _ _)
    (hermite_toeplitz_dual_det _ _) E (splitNK k n)
  rw [hermite_toeplitz_minor x E,Matrix.det_transpose] at h
  exact h

/-- General complementary beta-set duality. The proportionality constant
is explicitly nonzero and independent of the variable. -/
theorem hermite_beta_complement_duality {k n:ℕ} (E:Fin k ⊕ Fin n ≃ Fin (k+n)) :
    ∃ c:ℂ,c≠0 ∧ hermiteDegreeWronskian (directBetaDegrees E)=
      Polynomial.C c*(hermiteDegreeWronskian (dualBetaDegrees E)).comp (Polynomial.C Complex.I*X) := by
  let d:=directBetaDegrees E
  let e:=dualBetaDegrees E
  let num:=phaseFactor e*degreeFactor d
  let den:=phaseFactor (fun i:Fin k=>i.val)*reverseSign k*directSign E*degreeFactor e
  have hnum:num≠0 := mul_ne_zero (phaseFactor_ne e) (degreeFactor_ne d)
  have hden:den≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (phaseFactor_ne _) (reverseSign_ne k)) (directSign_ne E)) (degreeFactor_ne e)
  refine ⟨num/den,div_ne_zero hnum hden,?_⟩
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_X]
  have h:=dualMinor_phase_relation x E
  rw [dualMinor_complement] at h
  change phaseFactor (fun i:Fin k=>i.val)*reverseSign k*(directSign E*(hermiteNormalizedMatrix x d).det)=
    (hermiteNormalizedMatrix (Complex.I*x) e).det*phaseFactor e at h
  change (hermiteDegreeWronskian d).eval x=num/den*(hermiteDegreeWronskian e).eval (Complex.I*x)
  rw [hermite_wronskian_to_normalized,hermite_wronskian_to_normalized]
  field_simp [hden]
  unfold num den
  linear_combination degreeFactor d*degreeFactor e*h

end
end LaguerreDiscriminant
