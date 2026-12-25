module
public import LaguerreExceptionalSimplicity
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset
noncomputable section

/-- Every nonzero zero of the actual Laguerre determinant is simple,
including every exceptional parameter, without assuming the family's
Painlevé equation. -/
theorem laguerre_nonzero_roots_simple (m n:ℕ) (hn:0<n) (μ z:ℂ)
    (hz:z≠0) (hr:(laguerreT m n μ).IsRoot z) :
    (laguerreT m n μ).rootMultiplicity z=1 := by
  by_cases he : ∀ i∈range (m+n), μ+n+((i+1:ℕ):ℂ)≠0
  · exact laguerre_simple_away_exceptional hn μ z he hr
  · push_neg at he
    obtain ⟨i,hi,hμ⟩ := he
    let j := i+1
    have hj : 0<j := by dsimp [j]; omega
    have hj2 : j≤m+n := by have := Finset.mem_range.mp hi; dsimp [j]; omega
    have h : μ=-(j:ℂ)-n := by unfold j; push_cast at hμ ⊢; linear_combination hμ
    rw [h] at hr ⊢
    exact laguerre_exceptional_nonzero_simple hn hj hj2 z hz hr

theorem laguerre_stock_discriminant_explicit (m n:ℕ) (hn:0<n) (μ:ℂ) :
    (laguerreT m n μ).discr =
      (-1:ℂ)^((n*(m+1))*(n*(m+1)-1)/2) *
      (((laguerreT m n 0).leadingCoeff^(n*(m+1)+(n*(m+1)-1)) *
        fullGroupProduct (fun k:Fin (min (m+1) n)=>edgeWidth (m+1) n (k.val+1)) (factorialRatios m n) /
        otherExceptionalProduct m n (-(m+1:ℂ))) *
        ∏ i∈range (m+n), (μ+n+((i+1:ℕ):ℂ))^(exceptionalOrder m n (i+1))) /
      (laguerreT m n μ).leadingCoeff := by
  rw [←polynomialDiscriminant_eq_discr _ (by rw [laguerreT_degree]; exact Nat.mul_pos hn (by omega))]
  exact laguerre_discriminant_explicit m n hn μ

end
end LaguerreDiscriminant
