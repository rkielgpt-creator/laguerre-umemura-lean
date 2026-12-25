module
public import LaguerreUmemuraRootSimple
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section

abbrev RF := RatFunc ℂ
abbrev rp : ℂ[X] →+* RF := algebraMap _ _
abbrev rc : ℂ →+* RF := algebraMap _ _
def rt : RF := rp Polynomial.X

theorem rp_ne {p : ℂ[X]} (h:p≠0) : rp p≠0 := by
  intro hh
  apply h
  apply RatFunc.algebraMap_injective ℂ
  simpa using hh

def rd (f : RF) : RF :=
  rp (f.num.derivative*f.denom-f.num*f.denom.derivative)/(rp f.denom)^2

/-- The quotient rule is independent of the chosen numerator and denominator. -/
theorem rd_fraction (p q : ℂ[X]) (hq:q≠0) :
    rd (rp p/rp q)=(rp p.derivative*rp q-rp p*rp q.derivative)/(rp q)^2 := by
  let f : RF := rp p/rp q
  have h : f.num*q=p*f.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff hq).2 rfl
  have hd:=congrArg Polynomial.derivative h
  simp only [Polynomial.derivative_mul] at hd
  have h0:=congrArg rp h
  have h1:=congrArg rp hd
  simp only [map_mul] at h0
  simp only [map_mul,map_add] at h1
  change rd f=_
  unfold rd
  simp only [map_sub,map_mul]
  field_simp [rp_ne hq,rp_ne f.denom_ne_zero]
  linear_combination rp f.denom*rp q*h1-
    (rp f.denom.derivative*rp q+rp f.denom*rp q.derivative)*h0

theorem rd_poly (p : ℂ[X]) : rd (rp p)=rp p.derivative := by
  simpa using rd_fraction p 1 one_ne_zero

theorem rd_c (c : ℂ) : rd (rc c)=0 := by
  rw [show rc c=rp (Polynomial.C c) by rfl]
  rw [rd_poly,Polynomial.derivative_C,map_zero]

theorem rd_t : rd rt=1 := by
  rw [rt,rd_poly,Polynomial.derivative_X,map_one]

theorem rd_add (f g : RF) : rd (f+g)=rd f+rd g := by
  induction f using RatFunc.induction_on with
  | _ p q hq =>
    induction g using RatFunc.induction_on with
    | _ u v hv =>
      have hq' := rp_ne hq
      have hv' := rp_ne hv
      change rd (rp p/rp q+rp u/rp v)=rd (rp p/rp q)+rd (rp u/rp v)
      rw [show rp p/rp q+rp u/rp v=rp (p*v+q*u)/rp (q*v) by
        simp only [map_add,map_mul]; field_simp [hq',hv']]
      rw [rd_fraction _ _ (mul_ne_zero hq hv),rd_fraction _ _ hq,rd_fraction _ _ hv]
      simp only [Polynomial.derivative_mul,Polynomial.derivative_add,map_add,map_mul]
      field_simp [hq',hv'] <;> ring

theorem rd_mul (f g : RF) : rd (f*g)=rd f*g+f*rd g := by
  induction f using RatFunc.induction_on with
  | _ p q hq =>
    induction g using RatFunc.induction_on with
    | _ u v hv =>
      have hq' := rp_ne hq
      have hv' := rp_ne hv
      change rd (rp p/rp q*(rp u/rp v))=rd (rp p/rp q)*(rp u/rp v)+(rp p/rp q)*rd (rp u/rp v)
      rw [show rp p/rp q*(rp u/rp v)=rp (p*u)/rp (q*v) by
        simp [map_mul,div_mul_div_comm]]
      rw [rd_fraction _ _ (mul_ne_zero hq hv),rd_fraction _ _ hq,rd_fraction _ _ hv]
      simp only [Polynomial.derivative_mul,Polynomial.derivative_add,map_add,map_mul]
      field_simp [hq',hv'] <;> ring

theorem rd_zero : rd 0=0 := by simpa using rd_c 0

theorem rd_one : rd 1=0 := by simpa using rd_c 1

theorem rd_neg (f : RF) : rd (-f)=-rd f := by
  have h:=rd_add f (-f)
  rw [add_neg_cancel,rd_zero] at h
  linear_combination -h

theorem rd_sub (f g : RF) : rd (f-g)=rd f-rd g := by
  rw [sub_eq_add_neg,rd_add,rd_neg,sub_eq_add_neg]

theorem rd_inv (f : RF) : rd f⁻¹=-(rd f)/f^2 := by
  by_cases h : f=0
  · simp [h,rd_zero]
  have hh:=rd_mul f f⁻¹
  rw [mul_inv_cancel₀ h,rd_one] at hh
  field_simp [h] at hh ⊢
  linear_combination -hh

theorem rd_div (f g : RF) : rd (f/g)=(rd f*g-f*rd g)/g^2 := by
  by_cases h : g=0
  · simp [h,rd_zero]
  rw [div_eq_mul_inv,rd_mul,rd_inv]
  field_simp [h] <;> ring

theorem rd_pow (f : RF) (n : ℕ) : rd (f^n)=(n:RF)*f^(n-1)*rd f := by
  cases n with
  | zero => simp [rd_one]
  | succ n =>
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,rd_mul,ih]
      push_cast
      ring

/-- In characteristic zero, the constants of the rational-function field
with its formal derivative are exactly its coefficient field. -/
theorem rd_eq_zero_const (f : RF) (h : rd f=0) : ∃ c : ℂ, f=rc c := by
  by_cases hf : f=0
  · exact ⟨0,by simpa using hf⟩
  let N := f.num
  let D := f.denom
  have hN : N≠0 := RatFunc.num_ne_zero hf
  have hD : D≠0 := RatFunc.denom_ne_zero f
  have hpoly : N.derivative*D-N*D.derivative=0 := by
    change rp (N.derivative*D-N*D.derivative)/(rp D)^2=0 at h
    have ht := (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ (rp_ne hD))
    by_contra hn
    exact rp_ne hn ht
  have hcross : N.derivative*D=N*D.derivative := sub_eq_zero.mp hpoly
  have hdiv : N∣N.derivative*D := ⟨D.derivative,hcross⟩
  have hN' : N.derivative=0 :=
    Polynomial.dvd_derivative_iff.mp (f.isCoprime_num_denom.dvd_of_dvd_mul_right hdiv)
  have hD' : D.derivative=0 := by
    rw [hN',zero_mul] at hcross
    exact (mul_eq_zero.mp hcross.symm).resolve_left hN
  have hn := Polynomial.eq_C_of_derivative_eq_zero hN'
  have hd := Polynomial.eq_C_of_derivative_eq_zero hD'
  refine ⟨N.coeff 0/D.coeff 0,?_⟩
  rw [←RatFunc.num_div_denom f]
  change rp N/rp D=_
  rw [hn,hd]
  change rc (N.coeff 0)/rc (D.coeff 0)=_
  rw [map_div₀]
  simp

def ld (f : RF) : RF := rd f/f

theorem ld_mul {f g : RF} (hf:f≠0) (hg:g≠0) : ld (f*g)=ld f+ld g := by
  unfold ld
  rw [rd_mul]
  field_simp [hf,hg]

theorem ld_div {f g : RF} (hf:f≠0) (hg:g≠0) : ld (f/g)=ld f-ld g := by
  unfold ld
  rw [rd_div]
  field_simp [hf,hg] <;> ring

theorem ld_const_mul (c : ℂ) {f : RF} (hc:c≠0) (hf:f≠0) :
    ld (rc c*f)=ld f := by
  rw [ld_mul ((_root_.map_ne_zero rc).2 hc) hf]
  unfold ld
  rw [rd_c,zero_div,zero_add]

theorem ld_pow {f : RF} (hf:f≠0) (n:ℕ) : ld (f^n)=(n:RF)*ld f := by
  unfold ld
  rw [rd_pow]
  cases n with
  | zero => simp
  | succ n =>
    rw [pow_succ]
    simp only [Nat.succ_sub_one]
    field_simp [hf] <;> ring

end
end LaguerreDiscriminant
