module
public import LaguerreMinorOrder
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section

/-- Monic Laguerre polynomial (same convention as the rectangular Wronskians). -/
def monicLaguerre (n : ℕ) (a : ℂ) : ℂ[X] :=
  Polynomial.C ((-1:ℂ)^n*(n.factorial:ℂ))*laguerre n a

/-- Standard monic Laguerre three-term recurrence, stated as the explicit
input for the scaling argument. -/
def MonicRecurrence (L : ℕ→ℂ→ℂ[X]) : Prop :=
  (∀ a, L 0 a=1 ∧ L 1 a=X-Polynomial.C (a+1)) ∧
  (∀ n a, L (n+2) a=(X-Polynomial.C (2*(n+1:ℂ)+a+1))*L (n+1) a-
      Polynomial.C ((n+1:ℂ)*(n+1+a))*L n a)

/-- A polynomial family extending the rescaled Laguerre polynomials through
ε=0 without taking a limit. -/
def scaledHermite (ε : ℂ) : ℕ→ℂ[X]
  | 0 => 1
  | 1 => X-Polynomial.C ε
  | n+2 => (X-Polynomial.C ((2*(n+1:ℂ)+1)*ε))*scaledHermite ε (n+1)-
      Polynomial.C ((n+1:ℂ)*(1+(n+1)*ε^2))*scaledHermite ε n

def probabilistsHermite : ℕ→ℂ[X]
  | 0 => 1
  | 1 => X
  | n+2 => X*probabilistsHermite (n+1)-Polynomial.C (n+1:ℂ)*probabilistsHermite n

theorem scaledHermite_zero (n : ℕ) : scaledHermite 0 n=probabilistsHermite n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => simp [scaledHermite,probabilistsHermite]
  | more n ih ih' => simp [scaledHermite,probabilistsHermite,ih,ih']

theorem scaledHermite_eval (L : ℕ→ℂ→ℂ[X]) (h : MonicRecurrence L)
    {ε : ℂ} (he : ε≠0) (x : ℂ) (n : ℕ) :
    (scaledHermite ε n).eval x=ε^n*(L n ((ε⁻¹)^2)).eval ((ε⁻¹)^2+x/ε) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [scaledHermite,(h.1 _).1]
  | one =>
    simp only [scaledHermite,(h.1 _).2,eval_sub,eval_X,eval_C,pow_one]
    field_simp <;> ring
  | more n ih ih' =>
    rw [scaledHermite,eval_sub,eval_mul,eval_mul,eval_sub,eval_X,eval_C,eval_C,ih,ih',h.2]
    simp only [eval_sub,eval_mul,eval_X,eval_C,pow_succ]
    field_simp [he] <;> ring

/-- Algebraic form of the Hermite limit: for nonzero ε, the polynomial
family above is the scaled monic Laguerre recurrence. -/
theorem scaledHermite_identity (L : ℕ→ℂ→ℂ[X]) (h : MonicRecurrence L)
    {ε : ℂ} (he : ε≠0) (n : ℕ) :
    scaledHermite ε n=Polynomial.C (ε^n) *
      (L n ((ε⁻¹)^2)).comp (Polynomial.C ((ε⁻¹)^2)+Polynomial.C ε⁻¹*X) := by
  apply Polynomial.funext
  intro x
  rw [eval_mul,eval_C,eval_comp,eval_add,eval_mul,eval_C,eval_C,eval_X,scaledHermite_eval L h he]
  congr 2
  rw [div_eq_mul_inv,mul_comm]

end
end LaguerreDiscriminant
