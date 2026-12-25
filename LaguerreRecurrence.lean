module
public import LaguerreHermiteScale
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset
noncomputable section

theorem genBinom_left (a : ℂ) (r : ℕ) :
    a*genBinom (a-1) r=(r+1)*genBinom a (r+1) := by
  unfold genBinom
  rw [prod_range_succ',Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have he : (∏ i∈range r, (a-1-(i:ℂ)))=∏ i∈range r,(a-(i+1:ℕ)) := by
    apply prod_congr rfl
    intro i _
    push_cast
    ring
  rw [he]
  have h1 : (r:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero r
  field_simp <;> ring

theorem genBinom_right (a : ℂ) (r : ℕ) :
    (r+1:ℂ)*genBinom a (r+1)=(a-r)*genBinom a r := by
  rw [genBinom_succ]
  have h1 : (r:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero r
  field_simp <;> ring

theorem laguerre_X_coeff (D q : ℕ) (a : ℂ) (hq : q≤D+1) :
    (X*laguerre D a).coeff q= -(q:ℂ)*((-1:ℂ)^q/(q.factorial:ℂ))*
      genBinom (a+D) (D+1-q) := by
  cases q with
  | zero => simp
  | succ q =>
    rw [coeff_X_mul,coeff_laguerre,if_pos (by omega : q≤D)]
    rw [show D+1-(q+1)=D-q by omega,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    push_cast
    have h1 : (q:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero q
    have h2 : (q.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero q
    field_simp <;> ring

theorem laguerre_prev_coeff (D q : ℕ) (a : ℂ) (hD : 0<D) (hq : q≤D) :
    (D+a)*(laguerre (D-1) a).coeff q =
      ((-1:ℂ)^q/(q.factorial:ℂ))*(D-q:ℕ)*genBinom (a+D) (D-q) := by
  rw [coeff_laguerre]
  by_cases h : q=D
  · subst q
    simp [show ¬D≤D-1 by omega]
  · have hq' : q≤D-1 := by omega
    rw [if_pos hq',Nat.cast_sub (by omega : 1≤D)]
    have he : (D-q)=D-1-q+1 := by omega
    rw [he,Nat.cast_succ]
    have hh := genBinom_left (a+D) (D-1-q)
    simp only [Nat.cast_zero,zero_add,Nat.cast_succ]
    rw [show a+(D-1:ℂ)=a+D-1 by ring,show (D:ℂ)+a=a+D by ring]
    linear_combination ((-1:ℂ)^q/(q.factorial:ℂ))*hh

/-- The standard three-term Laguerre recurrence is an exact identity in the
paper's coefficient normalization. -/
theorem laguerre_recurrence (D : ℕ) (a : ℂ) (hD : 0<D) :
    Polynomial.C (D+1:ℂ)*laguerre (D+1) a =
      (Polynomial.C (2*D+a+1)-X)*laguerre D a-
       Polynomial.C (D+a)*laguerre (D-1) a := by
  ext q
  rw [sub_mul,Polynomial.coeff_sub,Polynomial.coeff_sub,
      Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]
  by_cases hq : q≤D
  · rw [laguerre_prev_coeff D q a hD hq,laguerre_X_coeff D q a (by omega),
      coeff_laguerre,if_pos (by omega : q≤D+1),coeff_laguerre,if_pos hq]
    have hbin := genBinom_pascal (a+D) (D-q)
    have hbin2 := genBinom_right (a+D) (D-q)
    have he : D+1-q=D-q+1 := by omega
    rw [he]
    push_cast [Nat.cast_sub hq] at hbin2 ⊢
    have hh : ((a:ℂ)+((D:ℂ)+1))=a+D+1 := by ring
    rw [hh,hbin]
    linear_combination ((-1:ℂ)^q/(q.factorial:ℂ))*hbin2
  · by_cases hq' : q≤D+1
    · have he : q=D+1 := by omega
      subst q
      rw [laguerre_X_coeff D (D+1) a (by omega),coeff_laguerre_top,coeff_laguerre,coeff_laguerre]
      simp [show ¬D+1≤D by omega,show ¬D+1≤D-1 by omega]
      ring
    · rw [coeff_laguerre,if_neg hq',coeff_laguerre,if_neg hq,coeff_laguerre,if_neg (by omega : ¬q≤D-1)]
      have hx : (X*laguerre D a).coeff q=0 := by
        apply coeff_eq_zero_of_natDegree_lt
        have hp := natDegree_mul_le (p:=X) (q:=laguerre D a)
        rw [natDegree_X,laguerre_natDegree] at hp
        omega
      simp [hx]

theorem monicLaguerre_base (a : ℂ) : monicLaguerre 0 a=1 ∧ monicLaguerre 1 a=X-Polynomial.C (a+1) := by
  constructor
  · simp [monicLaguerre,laguerre]
  · unfold monicLaguerre laguerre
    norm_num [Finset.sum_range_succ,genBinom_succ,Polynomial.monomial_zero_left,Polynomial.monomial_one_one_eq_X]
    ring

theorem monicLaguerre_rec : MonicRecurrence monicLaguerre := by
  refine ⟨monicLaguerre_base,?_⟩
  intro n a
  apply Polynomial.funext
  intro x
  have h := congrArg (fun p : ℂ[X] => p.eval x) (laguerre_recurrence (n+1) a (by omega))
  simp only [eval_mul,eval_C,eval_sub,eval_X,Nat.cast_succ,Nat.add_sub_cancel] at h
  simp only [monicLaguerre,eval_mul,eval_C,eval_sub,eval_X,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  linear_combination ((-1:ℂ)^n*(n.factorial:ℂ)*(n+1))*h

/-- The algebraic scaling is now proved for the actual monic Laguerre
polynomials, not a separately hypothesized recurrence. -/
theorem monicLaguerre_scaled_identity {ε : ℂ} (he : ε≠0) (n : ℕ) :
    scaledHermite ε n=Polynomial.C (ε^n) *
      (monicLaguerre n ((ε⁻¹)^2)).comp (Polynomial.C ((ε⁻¹)^2)+Polynomial.C ε⁻¹*X) :=
  scaledHermite_identity monicLaguerre monicLaguerre_rec he n

end
end LaguerreDiscriminant
