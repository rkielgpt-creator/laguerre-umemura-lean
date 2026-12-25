module
public import LaguerrePublishedPowers
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1000000

/-- Integer-valued expression f(a,p) from the paper, via its rational
definition. On every range in the theorem the rational is a nonnegative
integer, established by the earlier exact local-order identities. -/
def publishedF (a p:ℚ) : ℕ := (⌊exponent a p⌋).toNat

theorem publishedF_exact {a p:ℚ} {e:ℕ} (h:(e:ℚ)=exponent a p) :
    e=publishedF a p := by
  unfold publishedF
  rw [←h,Int.floor_natCast,Int.toNat_natCast]

theorem exceptionalFactors_ge (m k:ℕ) (hk:0<k) (α:ℂ) :
    (exceptionalProduct m (m+k)).eval α =
      (∏ i∈range m, (α+((i+1:ℕ):ℂ))^(publishedF (m+k-1:ℚ) (i+1:ℚ))) *
      (∏ i∈range k, (α+((m+i+1:ℕ):ℂ))^(publishedF (m+k-1-i:ℚ) (m+1:ℚ))) *
      (∏ i∈range m, (α+((m+k+i+1:ℕ):ℂ))^(publishedF m (m-i:ℕ))) := by
  unfold exceptionalProduct
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_neg_eq_add]
  rw [show m+(m+k)=m+k+m by omega,Finset.prod_range_add _ (m+k) m,Finset.prod_range_add _ m k]
  have h1 : (∏ i∈range m,(α+((i+1:ℕ):ℂ))^(exceptionalOrder m (m+k) (i+1))) =
      ∏ i∈range m,(α+((i+1:ℕ):ℂ))^(publishedF (m+k-1:ℚ) (i+1:ℚ)) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [publishedF_exact (order_cast_n_ge_m_left m k i (Finset.mem_range.mp hi))]
  have h2 : (∏ i∈range k,(α+((m+i+1:ℕ):ℂ))^(exceptionalOrder m (m+k) (m+i+1))) =
      ∏ i∈range k,(α+((m+i+1:ℕ):ℂ))^(publishedF (m+k-1-i:ℚ) (m+1:ℚ)) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [publishedF_exact (order_cast_n_ge_m_middle m k i (Finset.mem_range.mp hi))]
  have h3 : (∏ i∈range m,(α+((m+k+i+1:ℕ):ℂ))^(exceptionalOrder m (m+k) (m+k+i+1))) =
      ∏ i∈range m,(α+((m+k+i+1:ℕ):ℂ))^(publishedF m (m-i:ℕ)) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [publishedF_exact (order_cast_n_ge_m_right m k i (Finset.mem_range.mp hi) hk)]
  rw [h1,h2,h3]

theorem exceptionalFactors_le (n k:ℕ) (α:ℂ) :
    (exceptionalProduct (n+k) n).eval α =
      (∏ i∈range n, (α+((i+1:ℕ):ℂ))^(publishedF (n-1:ℚ) (i+1:ℚ))) *
      (∏ i∈range k, (α+((n+i+1:ℕ):ℂ))^(publishedF (n+i:ℚ) n)) *
      (∏ i∈range n, (α+((n+k+i+1:ℕ):ℂ))^(publishedF (n+k:ℚ) (n-i:ℕ))) := by
  unfold exceptionalProduct
  rw [Polynomial.eval_prod]
  simp only [Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_neg_eq_add]
  rw [Finset.prod_range_add _ (n+k) n,Finset.prod_range_add _ n k]
  have h1 : (∏ i∈range n,(α+((i+1:ℕ):ℂ))^(exceptionalOrder (n+k) n (i+1))) =
      ∏ i∈range n,(α+((i+1:ℕ):ℂ))^(publishedF (n-1:ℚ) (i+1:ℚ)) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [publishedF_exact (order_cast_n_le_m_left n k i (Finset.mem_range.mp hi))]
  have h2 : (∏ i∈range k,(α+((n+i+1:ℕ):ℂ))^(exceptionalOrder (n+k) n (n+i+1))) =
      ∏ i∈range k,(α+((n+i+1:ℕ):ℂ))^(publishedF (n+i:ℚ) n) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [publishedF_exact (order_cast_n_le_m_middle n k i (Finset.mem_range.mp hi))]
  have h3 : (∏ i∈range n,(α+((n+k+i+1:ℕ):ℂ))^(exceptionalOrder (n+k) n (n+k+i+1))) =
      ∏ i∈range n,(α+((n+k+i+1:ℕ):ℂ))^(publishedF (n+k:ℚ) (n-i:ℕ)) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [publishedF_exact (order_cast_n_le_m_right n k i (Finset.mem_range.mp hi))]
  rw [h1,h2,h3]

theorem laguerre_discriminant_formula_ge (m k:ℕ) (hk:0<k) (μ:ℂ) :
    (laguerreT m (m+k) μ).discr =
      (-1:ℂ)^((m+1)*((m+k)/2)) *
      (laguerreT m (m+k) μ).leadingCoeff^(2*((m+k)*(m+1)-1)) *
      ((((∏ i∈range m,radix i ^ ((i+1)^3)) *
       (∏ i∈range k,radix (m+i)^((m+i+1)*(m+1)^2)) *
       (∏ i∈range m,radix (m+k+i)^((m+k+i+1)*(m-i)^2))) /
      (∏ i∈range m,radix i ^ (2*(i+1)*(m-i)*(m+k-i-1)))):ℝ) *
      ((∏ i∈range m, (μ+(m+k:ℕ)+((i+1:ℕ):ℂ))^(publishedF (m+k-1:ℚ) (i+1:ℚ))) *
      (∏ i∈range k, (μ+(m+k:ℕ)+((m+i+1:ℕ):ℂ))^(publishedF (m+k-1-i:ℚ) (m+1:ℚ))) *
      (∏ i∈range m, (μ+(m+k:ℕ)+((m+k+i+1:ℕ):ℂ))^(publishedF m (m-i:ℕ)))) := by
  rw [laguerre_published_unified m (m+k) (by omega) μ,compactPower_n_ge_m m (m+k) (by omega)]
  rw [show m+k-m=k by omega]
  have h := exceptionalFactors_ge m k hk (μ+(m+k:ℕ))
  unfold exceptionalProduct at h
  rw [Polynomial.eval_prod] at h
  simp only [Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_neg_eq_add] at h
  push_cast at h ⊢
  rw [h]

theorem laguerre_discriminant_formula_le (n k:ℕ) (hn:0<n) (μ:ℂ) :
    (laguerreT (n+k) n μ).discr =
      (-1:ℂ)^((n+k+1)*(n/2)) *
      (laguerreT (n+k) n μ).leadingCoeff^(2*(n*(n+k+1)-1)) *
      ((((∏ i∈range n,radix i ^ ((i+1)^3)) *
       (∏ i∈range k,radix (n+i)^((n+i+1)*n^2)) *
       (∏ i∈range n,radix (n+k+i)^((n+k+i+1)*(n-i)^2))) /
      (∏ i∈range n,radix i ^ (2*(i+1)*(n+k-i)*(n-i-1)))):ℝ) *
      ((∏ i∈range n, (μ+n+((i+1:ℕ):ℂ))^(publishedF (n-1:ℚ) (i+1:ℚ))) *
      (∏ i∈range k, (μ+n+((n+i+1:ℕ):ℂ))^(publishedF (n+i:ℚ) n)) *
      (∏ i∈range n, (μ+n+((n+k+i+1:ℕ):ℂ))^(publishedF (n+k:ℚ) (n-i:ℕ)))) := by
  rw [laguerre_published_unified (n+k) n hn μ,compactPower_n_le_m (n+k) n (by omega)]
  rw [show n+k-n=k by omega]
  have h := exceptionalFactors_le n k (μ+n)
  unfold exceptionalProduct at h
  rw [Polynomial.eval_prod] at h
  simp only [Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_neg_eq_add] at h
  push_cast at h ⊢
  rw [h]

end
end LaguerreDiscriminant
