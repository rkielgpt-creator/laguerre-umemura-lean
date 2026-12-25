module
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic
@[expose] public section
namespace LaguerreDiscriminant
open Finset
noncomputable section

/-- Equation (1.4), written over the rationals to represent the exact
integer-valued exponents without truncated subtraction. -/
def exponent (a p : ℚ) : ℚ := a*p^2-p*(p-1)*(p-2)/3

theorem sum_odd (p : ℕ) : (∑ r ∈ range p, (2*(r+1:ℚ)-1))=(p:ℚ)^2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem local_discriminant_exponent (a : ℚ) (p : ℕ) :
    (∑ r ∈ range p, (2*(r+1:ℚ)-1)*(a+p+2-2*(r+1:ℚ))) - p =
      exponent a p := by
  induction p with
  | zero => simp [exponent]
  | succ p ih =>
    rw [sum_range_succ] 
    simp only [Nat.cast_succ] at *
    have hs := sum_odd p
    have he :
        (∑ r ∈ range p, (2*(r+1:ℚ)-1)*(a+(p+1)+2-2*(r+1:ℚ))) =
        (∑ r ∈ range p, (2*(r+1:ℚ)-1)*(a+p+2-2*(r+1:ℚ)))+
        (∑ r ∈ range p, (2*(r+1:ℚ)-1)) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro r _
      ring
    rw [he,hs]
    unfold exponent at ih ⊢
    linear_combination ih

def sumRise (a : ℚ) (p : ℕ) := ∑ j ∈ range p, exponent a (j+1:ℚ)
def sumDownA (a p : ℚ) (N : ℕ) := ∑ j ∈ range N, exponent (a-j) p
def sumUpA (a p : ℚ) (N : ℕ) := ∑ j ∈ range N, exponent (a+j) p

theorem sumRise_formula (a : ℚ) (p : ℕ) :
    sumRise a p=a*p*(p+1)*(2*p+1)/6-(p+1)*p*(p-1)*(p-2)/12 := by
  induction p with
  | zero => simp [sumRise]
  | succ p ih =>
    unfold sumRise at *
    rw [sum_range_succ,ih]
    push_cast
    unfold exponent
    ring

theorem sumDownA_formula (a p : ℚ) (N : ℕ) :
    sumDownA a p N=N*exponent a p-p^2*N*(N-1)/2 := by
  induction N with
  | zero => simp [sumDownA]
  | succ N ih =>
    unfold sumDownA at *
    rw [sum_range_succ,ih]
    push_cast
    unfold exponent
    ring

theorem sumUpA_formula (a p : ℚ) (N : ℕ) :
    sumUpA a p N=N*exponent a p+p^2*N*(N-1)/2 := by
  induction N with
  | zero => simp [sumUpA]
  | succ N ih =>
    unfold sumUpA at *
    rw [sum_range_succ,ih]
    push_cast
    unfold exponent
    ring

/-- Degree-sum equation (4.3) for the n>m regime, parametrized n=m+k.
The third block is reversed, without changing its sum. -/
theorem degree_sum_n_ge_m (m k : ℕ) :
    sumRise ((m+k:ℚ)-1) m+sumDownA ((m+k:ℚ)-1) (m+1) k+sumRise m m=
      ((m+k:ℚ)*(m+1))*((m+k:ℚ)*(m+1)-1)/2 := by
  rw [sumRise_formula,sumDownA_formula,sumRise_formula]
  unfold exponent
  ring

/-- Degree-sum equation (4.3) for the n≤m regime, parametrized m=n+k. -/
theorem degree_sum_n_le_m (n k : ℕ) :
    sumRise ((n:ℚ)-1) n+sumUpA n n k+sumRise (n+k:ℚ) n=
      ((n:ℚ)*(n+k+1))*((n:ℚ)*(n+k+1)-1)/2 := by
  rw [sumRise_formula,sumUpA_formula,sumRise_formula]
  unfold exponent
  ring

end
end LaguerreDiscriminant
