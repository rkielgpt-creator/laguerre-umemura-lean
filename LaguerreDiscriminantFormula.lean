module
public import LaguerreVertexFactorial
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset
noncomputable section

/-- Discriminant in the standard resultant convention, rather than the
resultant itself. -/
def polynomialDiscriminant (f:ℂ[X]) : ℂ :=
    (-1:ℂ)^(f.natDegree*(f.natDegree-1)/2)*derivativeResultant f/f.leadingCoeff

/-- The full all-index discriminant formula with the alternative explicit
factorial prefactor from the common origin scaling. All factors are
finite arithmetic products of integers and factorials; the equivalence to
the simplified power products in the published equations (1.5)-(1.6)
is a distinct combinatorial simplification. -/
theorem laguerre_discriminant_explicit (m n:ℕ) (hn:0<n) (μ:ℂ) :
    polynomialDiscriminant (laguerreT m n μ) =
      (-1:ℂ)^((n*(m+1))*(n*(m+1)-1)/2) *
      (((laguerreT m n 0).leadingCoeff^(n*(m+1)+(n*(m+1)-1)) *
        fullGroupProduct (fun k:Fin (min (m+1) n)=>edgeWidth (m+1) n (k.val+1)) (factorialRatios m n) /
        otherExceptionalProduct m n (-(m+1:ℂ))) *
        ∏ i∈range (m+n), (μ+n+((i+1:ℕ):ℂ))^(exceptionalOrder m n (i+1))) /
      (laguerreT m n μ).leadingCoeff := by
  unfold polynomialDiscriminant
  rw [laguerreT_degree]
  have hr := laguerreResultantBi_eval m n (μ+n)
  rw [add_sub_cancel_right] at hr
  rw [←hr,laguerre_discriminant_factorization m n hn,Polynomial.eval_mul,Polynomial.eval_C,laguerre_factorial_prefactor m n hn]
  unfold exceptionalProduct
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_neg_eq_add]

end
end LaguerreDiscriminant
