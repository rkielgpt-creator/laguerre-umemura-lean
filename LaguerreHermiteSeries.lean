module
public import LaguerreRectangularAbacus
public import Mathlib.RingTheory.PowerSeries.Derivative
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1000000

def hermiteCoeff (x:ℂ) (n:ℕ) : ℂ := (probabilistsHermite n).eval x/(n.factorial:ℂ)

def hermiteSeries (x:ℂ) : PowerSeries ℂ := PowerSeries.mk (hermiteCoeff x)

def hermiteDualSeries (x:ℂ) : PowerSeries ℂ :=
    PowerSeries.mk (fun n=>Complex.I^n*hermiteCoeff (Complex.I*x) n)

theorem hermiteCoeff_zero (x:ℂ) : hermiteCoeff x 0=1 := by simp [hermiteCoeff,probabilistsHermite]
theorem hermiteCoeff_one (x:ℂ) : hermiteCoeff x 1=x := by simp [hermiteCoeff,probabilistsHermite]

theorem hermiteCoeff_rec (x:ℂ) (n:ℕ) :
    hermiteCoeff x (n+2)*(n+2:ℂ)=x*hermiteCoeff x (n+1)-hermiteCoeff x n := by
  unfold hermiteCoeff
  rw [probabilistsHermite,Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
    Nat.factorial_succ (n+1),Nat.factorial_succ n]
  push_cast
  have h1 : (n:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero n
  have h2 : (n:ℂ)+1+1≠0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  have h3 : (n:ℂ)+2≠0 := by exact_mod_cast (by omega : n+2≠0)
  have hf : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  ring

theorem hermiteSeries_derivative (x:ℂ) :
    PowerSeries.derivative (hermiteSeries x)=
      (PowerSeries.C x-PowerSeries.X)*hermiteSeries x := by
  ext n
  rw [PowerSeries.coeff_derivative,sub_mul,map_sub,PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp [hermiteSeries,hermiteCoeff_zero,hermiteCoeff_one,PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [hermiteSeries,PowerSeries.coeff_mk,Nat.succ_eq_add_one,Nat.cast_succ]
    rw [show (n:ℂ)+1+1=n+2 by ring]
    exact hermiteCoeff_rec x n

theorem hermiteDualSeries_derivative (x:ℂ) :
    PowerSeries.derivative (hermiteDualSeries x)=
      (PowerSeries.C (-x)+PowerSeries.X)*hermiteDualSeries x := by
  ext n
  rw [PowerSeries.coeff_derivative,add_mul,map_add,PowerSeries.coeff_C_mul]
  cases n with
  | zero =>
    simp [hermiteDualSeries,hermiteCoeff_zero,hermiteCoeff_one,PowerSeries.coeff_zero_X_mul,pow_succ]
    rw [←mul_assoc,←pow_two,Complex.I_sq]
    ring
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [hermiteDualSeries,PowerSeries.coeff_mk,Nat.succ_eq_add_one,Nat.cast_succ]
    rw [show (n:ℂ)+1+1=n+2 by ring]
    have h := hermiteCoeff_rec (Complex.I*x) n
    rw [show n+1+1=n+2 by omega,show Complex.I^(n+2)=Complex.I^n*Complex.I^2 by rw [pow_add],Complex.I_sq,pow_succ]
    linear_combination -(Complex.I^n)*h

theorem hermiteSeries_mul_dual (x:ℂ) : hermiteSeries x*hermiteDualSeries x=1 := by
  have hD : PowerSeries.derivative (hermiteSeries x*hermiteDualSeries x)=0 := by
    rw [Derivation.leibniz,hermiteSeries_derivative,hermiteDualSeries_derivative]
    simp only [smul_eq_mul]
    rw [map_neg]
    ring
  ext n
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff,map_mul,map_one]
    simp [←PowerSeries.coeff_zero_eq_constantCoeff,hermiteSeries,hermiteDualSeries,hermiteCoeff_zero]
  | succ n =>
    have hc := congrArg (PowerSeries.coeff n) hD
    rw [PowerSeries.coeff_derivative,map_zero] at hc
    rw [PowerSeries.coeff_one,if_neg (Nat.succ_ne_zero n)]
    exact (mul_eq_zero.mp hc).resolve_right (by exact_mod_cast Nat.succ_ne_zero n)

theorem hermite_derivative_step (n:ℕ) :
    (probabilistsHermite (n+1)).derivative=Polynomial.C (n+1:ℂ)*probabilistsHermite n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [probabilistsHermite]
  | one => simp [probabilistsHermite,Polynomial.derivative_mul];ring
  | more n ih ih' =>
    rw [show n+2+1=(n+1)+2 by omega,probabilistsHermite,Polynomial.derivative_sub,
      Polynomial.derivative_mul,Polynomial.derivative_X,one_mul,Polynomial.derivative_C_mul,ih',ih]
    rw [show n+1+1=n+2 by omega,probabilistsHermite]
    push_cast
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X]
    ring

end
end LaguerreDiscriminant
