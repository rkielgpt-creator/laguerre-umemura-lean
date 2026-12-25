module
public import LaguerrePolynomial
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.Deriv.Mul
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

/-- Polynomial part of the derivative of exp(c z) p(z). -/
def expDerivative (c : ℂ) (p : ℂ[X]) : ℂ[X] :=
  p.derivative + Polynomial.C c * p

/-- The exponential factor is extracted exactly at every derivative order. -/
theorem iterated_expDerivative (c : ℂ) (p : ℂ[X]) (k : ℕ) :
    (deriv^[k]) (fun z : ℂ => Complex.exp (c*z) * p.eval z) =
      fun z => Complex.exp (c*z) * ((expDerivative c)^[k] p).eval z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    funext z
    rw [Function.iterate_succ_apply']
    let q := (expDerivative c)^[k] p
    change deriv (fun x : ℂ => Complex.exp (c*x) * q.eval x) z =
      Complex.exp (c*z) * (expDerivative c q).eval z
    have h₁ : HasDerivAt (fun x : ℂ => c*x) c z := by
      simpa using (hasDerivAt_id z).const_mul c
    have h₂ : HasDerivAt (fun x : ℂ => Complex.exp (c*x)) (Complex.exp (c*z)*c) z := (Complex.hasDerivAt_exp (c*z)).comp z h₁
    have h₃ := q.hasDerivAt z
    rw [show deriv (fun x : ℂ => Complex.exp (c*x)*q.eval x) z = _ from (h₂.mul h₃).deriv]
    simp [expDerivative]
    ring

/-- The left and right polynomial columns in the published mixed Wronskian. -/
def umemuraColumn (m n : ℕ) (κ : ℂ) (j : Fin (m+n)) : ℂ[X] :=
  if j.val < m then
    (laguerre (2*j.val+1) κ).comp (Polynomial.C (1/2:ℂ)*X)
  else
    (laguerre (2*(j.val-m)+1) κ).comp (Polynomial.C (-1/2:ℂ)*X)

def umemuraRate (m n : ℕ) (j : Fin (m+n)) : ℂ :=
  if j.val < m then -1/2 else 0

def umemuraMatrix (m n : ℕ) (κ : ℂ) : Matrix (Fin (m+n)) (Fin (m+n)) ℂ[X] :=
  Matrix.of fun i j => (expDerivative (umemuraRate m n j))^[i.val] (umemuraColumn m n κ j)

def umemuraNormalization (m n : ℕ) : ℂ :=
  (-1:ℂ)^m * 2^((m+n)*(m+n+1)/2) *
    (∏ j ∈ Finset.Ico 1 m, ((2*j+1).factorial:ℂ)/(j.factorial:ℂ)) *
    (∏ j ∈ Finset.Ico 1 n, ((2*j+1).factorial:ℂ)/(j.factorial:ℂ))

/-- Equations (7.1) and (7.2) as a polynomial determinant, with the exponential
factors removed from the left columns. -/
def umemura (m n : ℕ) (κ : ℂ) : ℂ[X] :=
  Polynomial.C (umemuraNormalization m n) * (umemuraMatrix m n κ).det

theorem umemuraNormalization_ne_zero (m n : ℕ) : umemuraNormalization m n ≠ 0 := by
  unfold umemuraNormalization
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))) _ ) _
  all_goals
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact div_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (by exact_mod_cast Nat.factorial_ne_zero _)

def umemuraAnalyticMatrix (m n : ℕ) (κ z : ℂ) :
    Matrix (Fin (m+n)) (Fin (m+n)) ℂ :=
  Matrix.of fun i j => (deriv^[i.val]) (fun x =>
    Complex.exp (umemuraRate m n j*x)*(umemuraColumn m n κ j).eval x) z

theorem umemura_exponential_wronskian (m n : ℕ) (κ z : ℂ) :
    (umemura m n κ).eval z =
      umemuraNormalization m n * Complex.exp ((m:ℂ)*z/2) *
      (umemuraAnalyticMatrix m n κ z).det := by
  classical
  let A := (Polynomial.evalRingHom z).mapMatrix (umemuraMatrix m n κ)
  let B : Matrix (Fin (m+n)) (Fin (m+n)) ℂ :=
    Matrix.diagonal fun j => Complex.exp (umemuraRate m n j*z)
  have hAB : umemuraAnalyticMatrix m n κ z = A*B := by
    ext i j
    unfold B
    rw [Matrix.mul_diagonal]
    simp only [A,umemuraAnalyticMatrix,umemuraMatrix,Matrix.of_apply,
      RingHom.mapMatrix_apply, iterated_expDerivative]
    exact mul_comm _ _
  have hB : B.det = Complex.exp (-(m:ℂ)*z/2) := by
    unfold B
    rw [Matrix.det_diagonal,←Complex.exp_sum]
    congr 1
    rw [Fin.sum_univ_add]
    have hleft (j : Fin m) : umemuraRate m n (Fin.castAdd n j) = -1/2 := by
      simp [umemuraRate,j.isLt]
    have hright (j : Fin n) : umemuraRate m n (Fin.natAdd m j) = 0 := by
      simp [umemuraRate, Nat.not_lt.mpr (Nat.le_add_right _ _)]
    simp [hleft,hright]
    ring
  unfold umemura
  rw [Polynomial.eval_mul,Polynomial.eval_C,
    show ((umemuraMatrix m n κ).det).eval z = A.det from
      (Polynomial.evalRingHom z).map_det _,
    hAB,Matrix.det_mul,hB]
  have hcancel : Complex.exp ((m:ℂ)*z/2)*Complex.exp (-(m:ℂ)*z/2)=1 := by
    rw [←Complex.exp_add]
    rw [show (m:ℂ)*z/2+-(m:ℂ)*z/2=0 by ring, Complex.exp_zero]
  calc
    _ = umemuraNormalization m n*A.det*(Complex.exp ((m:ℂ)*z/2)*Complex.exp (-(m:ℂ)*z/2)) := by rw [hcancel,mul_one]
    _ = _ := by ring

end
end LaguerreDiscriminant
