module
public import LaguerreRealRays
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1000000

def euler (p:ℂ[X]) : ℂ[X] := X*p.derivative

theorem euler_coeff (p:ℂ[X]) (q:ℕ) :
    (euler p).coeff q=(q:ℂ)*p.coeff q := by
  cases q with
  | zero => simp [euler]
  | succ q =>
    rw [euler,Polynomial.coeff_X_mul,Polynomial.coeff_derivative]
    push_cast
    ring

theorem laguerre_euler_shift (D:ℕ) (a:ℂ) :
    euler (laguerre D a)+Polynomial.C a*laguerre D a =
    Polynomial.C (D+a)*laguerre D (a-1) := by
  ext q
  rw [Polynomial.coeff_add,euler_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul]
  rw [coeff_laguerre,coeff_laguerre]
  by_cases hq:q≤D
  · rw [if_pos hq,if_pos hq,show a-1+(D:ℂ)=a+D-1 by ring]
    have hL := genBinom_left (a+D) (D-q)
    have hR := genBinom_right (a+D) (D-q)
    have he : (a+D)*genBinom (a+D-1) (D-q)=(a+q)*genBinom (a+D) (D-q) := by
      rw [hL,hR]
      push_cast [Nat.cast_sub hq]
      ring
    rw [show (D:ℂ)+a=a+D by ring]
    linear_combination -((-1:ℂ)^q/(q.factorial:ℂ))*he
  · rw [if_neg hq,if_neg hq]
    simp

theorem euler_C_mul (a:ℂ) (p:ℂ[X]) : euler (Polynomial.C a*p)=Polynomial.C a*euler p := by
  rw [euler,Polynomial.derivative_C_mul,euler]
  ring

theorem euler_add (p q:ℂ[X]) : euler (p+q)=euler p+euler q := by
  simp [euler,Polynomial.derivative_add,mul_add]

theorem euler_sub (p q:ℂ[X]) : euler (p-q)=euler p-euler q := by
  simp [euler,Polynomial.derivative_sub,mul_sub]

theorem euler_halfSquare (p:ℂ[X]) :
    euler (p.comp halfSquare)=Polynomial.C (2:ℂ)*(euler p).comp halfSquare := by
  rw [euler,Polynomial.derivative_comp,halfSquare_derivative,euler,Polynomial.mul_comp,Polynomial.X_comp]
  unfold halfSquare
  apply Polynomial.funext
  intro z
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
  ring

theorem euler_monomial_pow (d:ℕ) : euler ((X:ℂ[X])^d)=Polynomial.C (d:ℂ)*X^d := by
  cases d with
  | zero => simp [euler]
  | succ d =>
    rw [euler,Polynomial.derivative_X_pow]
    simp only [Nat.succ_eq_add_one,Nat.add_sub_cancel]
    rw [pow_succ]
    ring

def oddEulerProd : ℕ→ℂ[X]→ℂ[X]
  | 0,p => p
  | r+1,p => euler (oddEulerProd r p)-Polynomial.C (2*(r:ℂ)+1)*oddEulerProd r p

theorem oddEulerProd_C_mul (r:ℕ) (a:ℂ) (p:ℂ[X]) :
    oddEulerProd r (Polynomial.C a*p)=Polynomial.C a*oddEulerProd r p := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [oddEulerProd,ih,euler_C_mul,oddEulerProd]
    ring

theorem oddEulerProd_annihilates (r d:ℕ) (hd:d<r) :
    oddEulerProd r (X^(2*d+1))=0 := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h:d<r
    · rw [oddEulerProd,ih h]
      simp [euler]
    · have he:d=r := by omega
      subst d
      have hmon (k:ℕ) : ∃ a:ℂ, oddEulerProd k (X^(2*r+1))=Polynomial.C a*X^(2*r+1) := by
        induction k with
        | zero => exact ⟨1,by simp [oddEulerProd]⟩
        | succ k ih =>
          obtain ⟨a,ha⟩ := ih
          refine ⟨a*((2*r+1:ℕ):ℂ)-(2*(k:ℂ)+1)*a,?_⟩
          rw [oddEulerProd,ha,euler_C_mul,euler_monomial_pow,Polynomial.C_sub,Polynomial.C_mul,Polynomial.C_mul]
          ring
      obtain ⟨a,ha⟩ := hmon r
      rw [oddEulerProd,ha,euler_C_mul,euler_monomial_pow]
      push_cast
      ring

def oddEulerFactor (r D:ℕ) : ℂ :=
    ∏ k∈range r, (2*((D:ℂ)-(k:ℂ)-1/2))

theorem oddEulerFactor_ne (r D:ℕ) : oddEulerFactor r D≠0 := by
  unfold oddEulerFactor
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  intro h
  have hh:=congrArg Complex.re h
  norm_num at hh
  have hcast : (2*(D:ℝ)-2*(k:ℝ)-1:ℝ)=0 := by linarith
  have hz : (2*(D:ℤ)-2*(k:ℤ)-1:ℤ)=0 := by exact_mod_cast hcast
  omega

theorem oddEulerProd_laguerre (r D:ℕ) :
    oddEulerProd r ((laguerre D (-1/2)).comp halfSquare)=
      Polynomial.C (oddEulerFactor r D)*(laguerre D (-1/2-r)).comp halfSquare := by
  induction r with
  | zero => simp [oddEulerProd,oddEulerFactor]
  | succ r ih =>
    rw [oddEulerProd,ih,euler_C_mul,euler_halfSquare]
    have h:=laguerre_euler_shift D (-1/2-(r:ℂ))
    have h' : euler (laguerre D (-1/2-r)) =
        Polynomial.C ((D:ℂ)-1/2-r)*laguerre D (-1/2-(r:ℂ)-1)-
          Polynomial.C (-1/2-(r:ℂ))*laguerre D (-1/2-(r:ℂ)) := by
      rw [show (D:ℂ)-1/2-r=D+(-1/2-r) by ring]
      linear_combination h
    rw [h',Polynomial.sub_comp,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.mul_comp,Polynomial.C_comp]
    simp only [oddEulerFactor,Finset.prod_range_succ]
    push_cast
    rw [show (-1/2-(r:ℂ)-1)= -1/2-((r:ℂ)+1) by ring]
    simp only [Polynomial.C_mul]
    -- All remaining factors are constants in the polynomial ring.
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_C]
    ring

end
end LaguerreDiscriminant
