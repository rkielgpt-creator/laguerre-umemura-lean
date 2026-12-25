module
public import LaguerreMasudaPVLog
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section
set_option maxHeartbeats 1500000

theorem rt_ne_rc (c:ℂ) : rt≠rc c := by
  intro h
  apply Polynomial.X_ne_C c
  apply RatFunc.algebraMap_injective ℂ
  exact h

theorem special_pv_residual {K:Type*} [Field K] [CharZero K]
    (z D R:K) (hz:z≠0) (hm:2*D-z≠0) (hp:2*D+z≠0) :
    let q:=(2*D+z)/(2*D-z)
    let v:=4*D/((2*D-z)*(2*D+z))
    let v1:=8*D*z/((2*D-z)^2*(2*D+z)^2)
    v1-(-v/z+(1/2+1/(q-1))*v^2+D/z-(q+1)/(2*(q-1))+
      (q-1)^2*(R^2/8-R^2/(8*q^2))/z^2) =
      -4*D*z*(R^2-1)/((2*D-z)^2*(2*D+z)^2) := by
  dsimp
  have hq1 : (2*D+z)/(2*D-z)-1=2*z/(2*D-z) := by field_simp [hm];ring
  rw [hq1]
  generalize hA : 2*D-z=A at hm ⊢
  generalize hB : 2*D+z=B at hp ⊢
  field_simp [hz,hm,hp]
  rw [←hA,←hB]
  ring

theorem special_diag_param (D R:ℂ) (hD:D≠0)
    (hPV : let L:=rc D/rt
      let q:RF:=(2*L+1)/(2*L-1)
      rd (ld q)= -(ld q)/rt+(1/2+1/(q-1))*(ld q)^2+rc D/rt-
      (q+1)/(2*(q-1))+(q-1)^2*((rc R)^2/8-(rc R)^2/(8*q^2))/rt^2) :
    R^2=1 := by
  let z:=rt
  let A:=rc D
  let q:RF:=(2*A+z)/(2*A-z)
  let v:=4*A/((2*A-z)*(2*A+z))
  let v1:=8*A*z/((2*A-z)^2*(2*A+z)^2)
  have hz : z≠0:=rt_ne
  have hm : 2*A-z≠0 := by
    intro h
    have h' : z=rc (2*D) := by
      simp only [map_mul,map_ofNat]
      exact (sub_eq_zero.mp h).symm
    exact rt_ne_rc (2*D) h'
  have hp : 2*A+z≠0 := by
    intro h
    have h' : z=rc (-2*D) := by
      simp only [map_mul,map_ofNat,map_neg]
      linear_combination h
    exact rt_ne_rc (-2*D) h'
  have hq : (2*(A/z)+1)/(2*(A/z)-1)=q := by
    dsimp [q]
    have hm' : 2*(A/z)-1=(2*A-z)/z := by field_simp [hz] <;> ring
    have hp' : 2*(A/z)+1=(2*A+z)/z := by field_simp [hz] <;> ring
    rw [hm',hp']
    field_simp [hz,hm]
  change rd (ld ((2*(A/z)+1)/(2*(A/z)-1)))= _ at hPV
  rw [hq] at hPV
  have hdA : rd A=0 := rd_c _
  have hdz : rd z=1 := rd_t
  have hqD : rd q=4*A/(2*A-z)^2 := by
    unfold q
    rw [rd_div,rd_add,rd_sub,rd_mul,rd_two,hdA,hdz]
    ring
  have hv : ld q=v := by
    unfold ld v
    rw [hqD]
    dsimp [q]
    field_simp [hm,hp]
  have hvD : rd v=v1 := by
    unfold v v1
    rw [rd_div,rd_mul (4:RF) A,rd_mul (2*A-z) (2*A+z),rd_sub,rd_add,rd_mul (2:RF) A]
    have h4 : rd (4:RF)=0 := by simpa only [map_ofNat] using rd_c (4:ℂ)
    rw [rd_two,h4,hdA,hdz]
    field_simp [hm,hp]
    ring
  have hPV' : rd (ld q)= -(ld q)/z+(1/2+1/(q-1))*(ld q)^2+A/z-
      (q+1)/(2*(q-1))+(q-1)^2*((rc R)^2/8-(rc R)^2/(8*q^2))/z^2 := by
    exact hPV
  rw [hv,hvD] at hPV'
  have hres := special_pv_residual z A (rc R) hz hm hp
  change v1-(-v/z+(1/2+1/(q-1))*v^2+A/z-(q+1)/(2*(q-1))+
      (q-1)^2*((rc R)^2/8-(rc R)^2/(8*q^2))/z^2)=_ at hres
  rw [hPV',sub_self] at hres
  have hprod := (div_eq_zero_iff.mp hres.symm).resolve_right
    (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hp))
  have hA : A≠0 := (_root_.map_ne_zero rc).2 hD
  have h0 : (rc R)^2-1=0 := (mul_eq_zero.mp hprod).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) hA) hz)
  have h1 : rc (R^2-1)=0 := by simpa only [map_sub,map_pow,map_one] using h0
  exact sub_eq_zero.mp ((_root_.map_eq_zero rc).mp h1)

end
end LaguerreDiscriminant
