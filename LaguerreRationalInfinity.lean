module
public import LaguerreRationalDerivative
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- Rational functions vanishing at infinity, including the zero function.
Only the integer degree is needed; there is no analytic branch choice. -/
def VanishInf (f : RF) : Prop := f=0 ∨ f.intDegree<0
def BoundInf (f : RF) : Prop := f.intDegree≤0

theorem VanishInf.bound {f:RF} (h:VanishInf f) : BoundInf f := by
  rcases h with h|h
  · simp [BoundInf,h]
  · exact h.le

theorem vanInf_zero : VanishInf 0 := Or.inl rfl

theorem boundInf_const (c:ℂ) : BoundInf (rc c) := by
  change (RatFunc.C c).intDegree≤0
  simp

theorem vanInf_add {f g:RF} (hf:VanishInf f) (hg:VanishInf g) :
    VanishInf (f+g) := by
  rcases hf with hf|hf
  · simpa [hf] using hg
  rcases hg with hg|hg
  · rw [hg,add_zero]
    exact Or.inr hf
  by_cases h : f+g=0
  · exact Or.inl h
  · refine Or.inr ?_
    have hg0 : g≠0 := by intro hh; rw [hh,RatFunc.intDegree_zero] at hg; omega
    exact (RatFunc.intDegree_add_le hg0 h).trans_lt (max_lt hf hg)

theorem vanInf_neg {f:RF} (hf:VanishInf f) : VanishInf (-f) := by
  rcases hf with hf|hf
  · exact Or.inl (by simp [hf])
  · exact Or.inr (by simpa using hf)

theorem vanInf_sub {f g:RF} (hf:VanishInf f) (hg:VanishInf g) :
    VanishInf (f-g) := by rw [sub_eq_add_neg]; exact vanInf_add hf (vanInf_neg hg)

theorem boundInf_add {f g:RF} (hf:BoundInf f) (hg:BoundInf g) :
    BoundInf (f+g) := by
  by_cases h : f+g=0
  · simp [BoundInf,h]
  by_cases hg0 : g=0
  · simpa [hg0] using hf
  · exact (RatFunc.intDegree_add_le hg0 h).trans (max_le hf hg)

theorem boundInf_neg {f:RF} (hf:BoundInf f) : BoundInf (-f) := by simpa [BoundInf] using hf

theorem boundInf_sub {f g:RF} (hf:BoundInf f) (hg:BoundInf g) :
    BoundInf (f-g) := by rw [sub_eq_add_neg]; exact boundInf_add hf (boundInf_neg hg)

theorem boundInf_mul {f g:RF} (hf:BoundInf f) (hg:BoundInf g) :
    BoundInf (f*g) := by
  by_cases hf0 : f=0
  · simp [BoundInf,hf0]
  by_cases hg0 : g=0
  · simp [BoundInf,hg0]
  unfold BoundInf at *
  rw [RatFunc.intDegree_mul hf0 hg0]
  omega

theorem boundInf_pow {f:RF} (h:BoundInf f) (n:ℕ) : BoundInf (f^n) := by
  induction n with
  | zero => simp [BoundInf]
  | succ n ih => rw [pow_succ]; exact boundInf_mul ih h

theorem boundInf_nat (n:ℕ) : BoundInf (n:RF) := by
  have h:=boundInf_const (n:ℂ)
  simpa only [map_natCast] using h

theorem vanInf_mul_bound {f g:RF} (hf:VanishInf f) (hg:BoundInf g) :
    VanishInf (f*g) := by
  rcases hf with hf|hf
  · exact Or.inl (by simp [hf])
  by_cases hh : g=0
  · exact Or.inl (by simp [hh])
  have hf0 : f≠0 := by intro h; rw [h,RatFunc.intDegree_zero] at hf; omega
  refine Or.inr ?_
  unfold BoundInf at hg
  rw [RatFunc.intDegree_mul hf0 hh]
  omega

theorem bound_mul_vanInf {f g:RF} (hf:BoundInf f) (hg:VanishInf g) :
    VanishInf (f*g) := by rw [mul_comm]; exact vanInf_mul_bound hg hf

theorem vanInf_pow {f:RF} (h:VanishInf f) (k:ℕ) (hk:0<k) : VanishInf (f^k) := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [pow_succ]
      exact vanInf_mul_bound (ih (by omega)) h.bound

theorem vanInf_const_zero {c:ℂ} (h:VanishInf (rc c)) : c=0 := by
  rcases h with h|h
  · exact (_root_.map_eq_zero rc).mp h
  · change (RatFunc.C c).intDegree<0 at h
    simp at h

theorem vanInf_fraction {f g:ℂ[X]} (hg:g≠0) (h: f=0 ∨ f.natDegree<g.natDegree) :
    VanishInf (rp f/rp g) := by
  rcases h with h|h
  · exact Or.inl (by simp [h])
  by_cases hf : f=0
  · exact Or.inl (by simp [hf])
  · refine Or.inr ?_
    rw [RatFunc.intDegree_div (rp_ne hf) (rp_ne hg),RatFunc.intDegree_polynomial,RatFunc.intDegree_polynomial]
    omega

theorem ld_vanishInf {f:ℂ[X]} (hf:f≠0) : VanishInf (ld (rp f)) := by
  unfold ld
  rw [rd_poly]
  apply vanInf_fraction hf
  by_cases h : f.natDegree=0
  · exact Or.inl (Polynomial.derivative_eq_zero.2 h)
  · exact Or.inr (Polynomial.natDegree_derivative_lt h)

theorem ld_inf_degree {f:ℂ[X]} (hf:f≠0) :
    VanishInf (rt*ld (rp f)-rc (f.natDegree:ℂ)) := by
  let N := X*f.derivative-Polynomial.C (f.natDegree:ℂ)*f
  have he : rt*ld (rp f)-rc (f.natDegree:ℂ)=rp N/rp f := by
    unfold ld
    rw [rd_poly]
    dsimp [N,rt]
    simp only [map_mul,map_sub]
    change rp X*(rp f.derivative/rp f)-rp (Polynomial.C (f.natDegree:ℂ))=_
    field_simp [rp_ne hf]
  rw [he]
  apply vanInf_fraction hf
  by_cases hN : N=0
  · exact Or.inl hN
  · refine Or.inr ?_
    have hd : f.natDegree≠0 := by
      intro hz
      apply hN
      dsimp [N]
      rw [Polynomial.derivative_eq_zero.2 hz,hz]
      simp
    have he : f.derivative.natDegree+1≤f.natDegree := by
      have := Polynomial.natDegree_derivative_lt hd
      omega
    have hle : N.natDegree≤f.natDegree := by
      unfold N
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_mul_le).trans (by simpa [add_comm] using he)
      · exact (Polynomial.natDegree_mul_le).trans (by simp)
    have htop : N.coeff f.natDegree=0 := by
      unfold N
      have hsucc : f.natDegree-1+1=f.natDegree := by omega
      have hx := Polynomial.coeff_X_mul f.derivative (f.natDegree-1)
      rw [hsucc] at hx
      rw [Polynomial.coeff_sub,hx,Polynomial.coeff_C_mul,Polynomial.coeff_derivative,hsucc]
      push_cast [Nat.cast_sub (by omega : 1≤f.natDegree)]
      ring
    by_contra! hn
    have heq : N.natDegree=f.natDegree:=le_antisymm hle hn
    have hh : N.coeff N.natDegree≠0 := by
      change N.leadingCoeff≠0
      exact Polynomial.leadingCoeff_ne_zero.mpr hN
    rw [heq] at hh
    exact hh htop

theorem rd_rt_vanishInf {f:RF} (hf:VanishInf f) : VanishInf (rt*rd f) := by
  rcases hf with hf|hf
  · simp [hf,rd_zero,vanInf_zero]
  let N:=f.num
  let D:=f.denom
  have hn : N.natDegree<D.natDegree := by
    change (N.natDegree:ℤ)-(D.natDegree:ℤ)<0 at hf
    omega
  have hf0:f≠0 := by intro h; rw [h,RatFunc.intDegree_zero] at hf;omega
  have hN : N≠0 := RatFunc.num_ne_zero hf0
  have hD : D≠0 := RatFunc.denom_ne_zero f
  let A:=N.derivative*D-N*D.derivative
  have he : rt*rd f=rp (X*A)/rp (D^2) := by
    unfold rd
    change rt*(rp A/(rp D)^2)=_
    simp only [map_mul,map_pow,rt]
    ring
  rw [he]
  apply vanInf_fraction (pow_ne_zero _ hD)
  by_cases ha : A=0
  · exact Or.inl (by simp [ha])
  · refine Or.inr ?_
    have hle1 : (N.derivative*D).natDegree≤N.natDegree+D.natDegree-1 := by
      by_cases h : N.derivative=0
      · simp [h]
      · have hN0 : N.natDegree≠0 := fun he=>h (Polynomial.derivative_eq_zero.2 he)
        have h0:=Polynomial.natDegree_derivative_lt hN0
        have hm:=Polynomial.natDegree_mul_le (p:=N.derivative) (q:=D)
        omega
    have hle2 : (N*D.derivative).natDegree≤N.natDegree+D.natDegree-1 := by
      have h0:=Polynomial.natDegree_derivative_lt (show D.natDegree≠0 by omega)
      have hm:=Polynomial.natDegree_mul_le (p:=N) (q:=D.derivative)
      omega
    have hA : A.natDegree≤N.natDegree+D.natDegree-1 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le hle1 hle2)
    rw [Polynomial.natDegree_pow]
    have hm:=Polynomial.natDegree_mul_le (p:=(X:ℂ[X])) (q:=A)
    rw [Polynomial.natDegree_X] at hm
    omega

end
end LaguerreDiscriminant
