module
public import LaguerreUmemuraUniversal
public import LaguerreRecurrence
public import Mathlib.RingTheory.PowerSeries.Derivative
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

def ordinaryLaguerreSeries (a z : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk (fun k=>(laguerre k a).eval z)

@[simp] theorem ordinaryLaguerreSeries_coeff (a z : ℂ) (k : ℕ) :
    PowerSeries.coeff k (ordinaryLaguerreSeries a z)=(laguerre k a).eval z := by
  simp [ordinaryLaguerreSeries]

theorem laguerre_zero_eval (a z : ℂ) : (laguerre 0 a).eval z=1 := by simp [laguerre]

theorem laguerre_one_eval (a z : ℂ) : (laguerre 1 a).eval z=a+1-z := by
  simp [laguerre,Finset.sum_range_succ,genBinom_succ,Polynomial.eval_monomial]
  ring

theorem ordinaryLaguerreSeries_ode (a z : ℂ) :
    ((1:PowerSeries ℂ)-PowerSeries.X)^2*PowerSeries.derivative (ordinaryLaguerreSeries a z) =
      (PowerSeries.C (a+1-z)-PowerSeries.C (a+1)*PowerSeries.X)*ordinaryLaguerreSeries a z := by
  let F := ordinaryLaguerreSeries a z
  let D := PowerSeries.derivative F
  change (1-PowerSeries.X)^2*D=(PowerSeries.C (a+1-z)-PowerSeries.C (a+1)*PowerSeries.X)*F
  have hL : (1-PowerSeries.X)^2*D=D-PowerSeries.C (2:ℂ)*(PowerSeries.X^1*D)+PowerSeries.X^2*D := by
    have hc : PowerSeries.C (2:ℂ)=(2:PowerSeries ℂ) := by exact map_natCast (PowerSeries.C (R:=ℂ)) 2
    rw [hc]
    ring
  have hR : (PowerSeries.C (a+1-z)-PowerSeries.C (a+1)*PowerSeries.X)*F =
      PowerSeries.C (a+1-z)*F-PowerSeries.C (a+1)*(PowerSeries.X^1*F) := by ring
  rw [hL,hR]
  apply PowerSeries.ext
  intro n
  rw [map_add,map_sub,map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_X_pow_mul',PowerSeries.coeff_X_pow_mul']
  simp only [D,F,PowerSeries.coeff_derivative,ordinaryLaguerreSeries_coeff]
  cases n with
  | zero => norm_num [laguerre_zero_eval,laguerre_one_eval]
  | succ n =>
    cases n with
    | zero =>
      norm_num [laguerre_zero_eval,laguerre_one_eval]
      have h := congrArg (fun q : ℂ[X]=>q.eval z) (laguerre_recurrence 1 a (by omega))
      simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X] at h
      norm_num [laguerre_zero_eval,laguerre_one_eval] at h
      linear_combination h
    | succ n =>
      simp only [Nat.succ_eq_add_one,show 1≤n+1+1 by omega,show 2≤n+1+1 by omega,ite_true]
      rw [show n+1+1-1=n+1 by omega,show n+1+1-2=n by omega]
      have h := congrArg (fun q : ℂ[X]=>q.eval z) (laguerre_recurrence (n+2) a (by omega))
      simp only [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X] at h
      rw [show n+2-1=n+1 by omega] at h
      push_cast at h ⊢
      linear_combination h

@[simp] theorem ordinaryLaguerreSeries_constant (a z : ℂ) :
    PowerSeries.constantCoeff (ordinaryLaguerreSeries a z)=1 := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff,ordinaryLaguerreSeries_coeff,laguerre_zero_eval]

theorem ordinaryLaguerreSeries_inverse (a z : ℂ) :
    ordinaryLaguerreSeries a z * ordinaryLaguerreSeries (-a-2) (-z)=1 := by
  let F:=ordinaryLaguerreSeries a z
  let G:=ordinaryLaguerreSeries (-a-2) (-z)
  let B:PowerSeries ℂ:=((1:PowerSeries ℂ)-PowerSeries.X)^2
  let E:PowerSeries ℂ:=PowerSeries.C (a+1-z)-PowerSeries.C (a+1)*PowerSeries.X
  have hf : B*PowerSeries.derivative F=E*F := ordinaryLaguerreSeries_ode a z
  have hg : B*PowerSeries.derivative G=(-E)*G := by
    have h := ordinaryLaguerreSeries_ode (-a-2) (-z)
    change B*PowerSeries.derivative G=_
    change B*PowerSeries.derivative G=_ at h
    rw [show -a-2+1-(-z)=-(a+1-z) by ring,
        show -a-2+1=-(a+1) by ring,map_neg,map_neg] at h
    convert h using 1 <;> dsimp [E] <;> ring
  have hprod : B*PowerSeries.derivative (F*G)=0 := by
    rw [Derivation.leibniz]
    change B*(F*PowerSeries.derivative G+G*PowerSeries.derivative F)=0
    calc
      _ = F*(B*PowerSeries.derivative G)+G*(B*PowerSeries.derivative F) := by ring
      _ = _ := by rw [hf,hg]; ring
  have hn : B≠0 := by
    intro h
    have hc := congrArg (PowerSeries.constantCoeff (R:=ℂ)) h
    simp [B] at hc
  have hd : PowerSeries.derivative (F*G)=0 := (mul_eq_zero.mp hprod).resolve_left hn
  apply PowerSeries.ext
  intro k
  cases k with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff,F,G]
  | succ k =>
    have hh := congrArg (PowerSeries.coeff k) hd
    rw [PowerSeries.coeff_derivative,map_zero] at hh
    have hc : (k:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero k
    have he := (mul_eq_zero.mp hh).resolve_right hc
    simpa [PowerSeries.coeff_one] using he

/-- Multiplying a series by its sign-rescaling gives an even series independently
of its coefficients. This supplies the triangular parity change for the
universal-character determinant. -/
def paritySeries (a z : ℂ) : PowerSeries ℂ :=
  ordinaryLaguerreSeries (-a-2) (-z) *
    PowerSeries.rescale (-1:ℂ) (ordinaryLaguerreSeries (-a-2) (-z))

theorem paritySeries_constant (a z : ℂ) : PowerSeries.constantCoeff (paritySeries a z)=1 := by
  rw [paritySeries,map_mul,ordinaryLaguerreSeries_constant,one_mul,
    ←PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_rescale,ordinaryLaguerreSeries_coeff,laguerre_zero_eval]
  simp

theorem paritySeries_even (a z : ℂ) :
    PowerSeries.rescale (-1:ℂ) (paritySeries a z)=paritySeries a z := by
  unfold paritySeries
  rw [map_mul,←RingHom.comp_apply,←PowerSeries.rescale_mul]
  norm_num
  exact mul_comm _ _

theorem paritySeries_coeff_odd (a z : ℂ) (k : ℕ) (h : Odd k) :
    PowerSeries.coeff k (paritySeries a z)=0 := by
  have he := congrArg (PowerSeries.coeff k) (paritySeries_even a z)
  rw [PowerSeries.coeff_rescale,Odd.neg_one_pow h] at he
  simp only [neg_one_mul] at he
  linear_combination -(1/2:ℂ)*he

theorem ordinaryLaguerreSeries_reflect (a z : ℂ) :
    ordinaryLaguerreSeries (-a-2) (-z)=
      paritySeries a z * PowerSeries.rescale (-1:ℂ) (ordinaryLaguerreSeries a z) := by
  unfold paritySeries
  rw [mul_assoc,←map_mul]
  have h : ordinaryLaguerreSeries (-a-2) (-z)*ordinaryLaguerreSeries a z=1 :=
    (mul_comm _ _).trans (ordinaryLaguerreSeries_inverse a z)
  rw [h,map_one,mul_one]

end
end LaguerreDiscriminant
