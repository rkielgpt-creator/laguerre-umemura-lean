module
public import LaguerreClusterComplete
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem laguerre_mixed_recurrence (D:ℕ) (a:ℂ) :
    Polynomial.C (D+1:ℂ)*laguerre (D+1) a =
    Polynomial.C (D+a+1)*laguerre D a-X*laguerre D (a+1) := by
  ext q
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_sub,Polynomial.coeff_C_mul]
  by_cases hq:q≤D
  · rw [coeff_laguerre,if_pos (by omega:q≤D+1),coeff_laguerre,if_pos hq,
        laguerre_X_coeff D q (a+1) (by omega)]
    have hb := genBinom_left (a+D+1) (D-q)
    rw [show a+D+1-1=a+D by ring,show D-q+1=D+1-q by omega] at hb
    push_cast [Nat.cast_sub hq] at hb ⊢
    rw [show a+(D:ℂ)+1=a+1+D by ring] at hb
    rw [show a+((D:ℂ)+1)=a+1+D by ring]
    linear_combination -((-1:ℂ)^q/(q.factorial:ℂ))*hb
  · by_cases hq':q≤D+1
    · have he:q=D+1 := by omega
      subst q
      rw [coeff_laguerre_top,coeff_laguerre,if_neg (by omega : ¬ D+1≤D),
        laguerre_X_coeff D (D+1) (a+1) (by omega)]
      simp
      ring
    · rw [coeff_laguerre,if_neg hq',coeff_laguerre,if_neg hq]
      have hx : (X*laguerre D (a+1)).coeff q=0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have hh:=natDegree_mul_le (p:=(X:ℂ[X])) (q:=laguerre D (a+1))
        rw [natDegree_X,laguerre_natDegree] at hh
        omega
      simp [hx]

theorem monicLaguerre_mixed_recurrence (D:ℕ) (a:ℂ) :
    monicLaguerre (D+1) a = X*monicLaguerre D (a+1)-
      Polynomial.C (D+a+1)*monicLaguerre D a := by
  apply Polynomial.funext
  intro x
  have h := congrArg (fun p:ℂ[X]=>p.eval x) (laguerre_mixed_recurrence D a)
  simp only [eval_mul,eval_C,eval_X,eval_sub] at h
  simp only [monicLaguerre,eval_mul,eval_C,eval_X,eval_sub,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  push_cast at h ⊢
  linear_combination -((-1:ℂ)^D*(D.factorial:ℂ))*h

theorem monicLaguerre_param_shift (D:ℕ) (a:ℂ) :
    monicLaguerre (D+1) a=monicLaguerre (D+1) (a+1)+
      Polynomial.C (D+1:ℂ)*monicLaguerre D (a+1) := by
  apply Polynomial.funext
  intro x
  have h := congrArg (fun p:ℂ[X]=>p.eval x) (laguerre_param_shift D (a+1))
  rw [show a+1-1=a by ring] at h
  simp only [eval_sub] at h
  simp only [monicLaguerre,eval_mul,eval_C,eval_add,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  push_cast
  linear_combination (-1:ℂ)^D*(-1)*(D+1)*(D.factorial:ℂ)*h

def halfSquare : ℂ[X] := Polynomial.C (1/2:ℂ)*X^2

theorem hermite_parity_laguerre (q:ℕ) :
    probabilistsHermite (2*q)=Polynomial.C ((2:ℂ)^q)*(monicLaguerre q (-1/2)).comp halfSquare ∧
    probabilistsHermite (2*q+1)= X*Polynomial.C ((2:ℂ)^q)*(monicLaguerre q (1/2)).comp halfSquare := by
  induction q with
  | zero => simp [probabilistsHermite,(monicLaguerre_base _).1]
  | succ q ih =>
    have hh : probabilistsHermite (2*(q+1)) =
        X*probabilistsHermite (2*q+1)-Polynomial.C ((2*q+1:ℕ):ℂ)*probabilistsHermite (2*q) := by
      rw [show 2*(q+1)=2*q+2 by omega,probabilistsHermite]
      push_cast
      rfl
    have ho : probabilistsHermite (2*(q+1)+1) =
        X*probabilistsHermite (2*(q+1))-Polynomial.C ((2*q+2:ℕ):ℂ)*probabilistsHermite (2*q+1) := by
      rw [show 2*(q+1)+1=(2*q+1)+2 by omega,probabilistsHermite]
      push_cast
      ring_nf
    have he : probabilistsHermite (2*(q+1))=Polynomial.C ((2:ℂ)^(q+1))*
        (monicLaguerre (q+1) (-1/2)).comp halfSquare := by
      rw [hh,ih.1,ih.2,monicLaguerre_mixed_recurrence,pow_succ]
      rw [show (-1/2:ℂ)+1=1/2 by ring]
      simp only [Polynomial.sub_comp,Polynomial.mul_comp,Polynomial.X_comp,Polynomial.C_comp]
      apply Polynomial.funext
      intro x
      simp [halfSquare,pow_succ]
      ring
    refine ⟨he,?_⟩
    rw [ho,he,ih.2,monicLaguerre_param_shift q (-1/2),pow_succ]
    rw [show (-1/2:ℂ)+1=1/2 by ring]
    simp only [Polynomial.add_comp,Polynomial.mul_comp,Polynomial.C_comp]
    apply Polynomial.funext
    intro x
    simp
    ring

end
end LaguerreDiscriminant
