module
public import LaguerrePrefixIndicators
@[expose] public section
namespace LaguerreDiscriminant
open Finset
noncomputable section
set_option maxHeartbeats 1000000

def literalNumeratorExponent (M N t:ℕ) : ℚ :=
  ∑ i∈range (min M N), ((if edgeWidth M N (i+1)=t then (t:ℚ) else 0)
    + ratioWeight M N i * (
      (if t ≤ i then 2 else 0) +
      (if t ≤ edgeWidth M N (i+1) then 2 else 0) +
      (if t ≤ edgeWidth M N (i+1)-1 then 2 else 0) -
      (if t ≤ M+N-i-1 then 2 else 0) -
      (if t ≤ M-i-1 then 1 else 0) -
      (if t ≤ N-i-1 then 1 else 0)))

theorem ratio_prefix_sub (M N t:ℕ) (ht:0<t) :
    (∑ i∈range (min M N),if t ≤ M+N-i-1 then ratioWeight M N i else 0)=clippedPrefix M N (M+N-t:ℕ) := by
  rw [←ratio_prefix_indicator]
  apply Finset.sum_congr rfl
  intro i hi
  have he : t≤M+N-i-1 ↔ i<M+N-t := by omega
  simp only [he]

theorem ratio_prefix_sub_left (M N t:ℕ) (ht:0<t) :
    (∑ i∈range (min M N),if t ≤ M-i-1 then ratioWeight M N i else 0)=clippedPrefix M N (M-t:ℕ) := by
  rw [←ratio_prefix_indicator]
  apply Finset.sum_congr rfl
  intro i hi
  have he : t≤M-i-1 ↔ i<M-t := by omega
  simp only [he]

theorem ratio_prefix_sub_right (M N t:ℕ) (ht:0<t) :
    (∑ i∈range (min M N),if t ≤ N-i-1 then ratioWeight M N i else 0)=clippedPrefix M N (N-t:ℕ) := by
  rw [←ratio_prefix_indicator]
  apply Finset.sum_congr rfl
  intro i hi
  have he : t≤N-i-1 ↔ i<N-t := by omega
  simp only [he]

theorem clippedPrefix_sub_nat (M N t a:ℕ) :
    clippedPrefix M N (a-t:ℕ)=clippedPrefix M N ((a:ℚ)-t) := by
  unfold clippedPrefix
  by_cases h:t≤a
  · have h' : (t:ℚ)≤a := by exact_mod_cast h
    rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr h')]
  · have h' : (a:ℚ)≤t := by exact_mod_cast (show a≤t by omega)
    rw [Nat.sub_eq_zero_of_le (by omega : a≤t),Nat.cast_zero,max_self,max_eq_left (sub_nonpos.mpr h')]

theorem literalNumeratorExponent_eq (M N t:ℕ) (ht:0<t) (htS:t≤M+N) :
    literalNumeratorExponent M N t=numeratorExponent M N t := by
  unfold literalNumeratorExponent numeratorExponent
  have he (i:ℕ) : ratioWeight M N i * (
      (if t ≤ i then 2 else 0) +
      (if t ≤ edgeWidth M N (i+1) then 2 else 0) +
      (if t ≤ edgeWidth M N (i+1)-1 then 2 else 0) -
      (if t ≤ M+N-i-1 then 2 else 0) -
      (if t ≤ M-i-1 then 1 else 0) -
      (if t ≤ N-i-1 then 1 else 0)) =
        2*(if t ≤ i then ratioWeight M N i else 0) +
        2*(if t ≤ edgeWidth M N (i+1) then ratioWeight M N i else 0) +
        2*(if t ≤ edgeWidth M N (i+1)-1 then ratioWeight M N i else 0) -
        2*(if t ≤ M+N-i-1 then ratioWeight M N i else 0) -
        (if t ≤ M-i-1 then ratioWeight M N i else 0) -
        (if t ≤ N-i-1 then ratioWeight M N i else 0) := by
    split_ifs <;> ring
  simp_rw [he]
  repeat' first | rw [Finset.sum_add_distrib] | rw [Finset.sum_sub_distrib]
  repeat' rw [←Finset.mul_sum]
  rw [width_equal_sum M N t ht htS,ratio_suffix_indicator,even_width_prefix M N t ht htS,
    odd_width_prefix M N t ht htS,ratio_prefix_sub M N t ht,ratio_prefix_sub_left M N t ht,
    ratio_prefix_sub_right M N t ht]
  have hmid := width_prefix_midpoint M N t ht htS
  have hS : clippedPrefix M N (M+N-t:ℕ)=clippedPrefix M N ((M:ℚ)+N-t) := by
    rw [clippedPrefix_sub_nat]
    push_cast
    rfl
  rw [hS,clippedPrefix_sub_nat,clippedPrefix_sub_nat]
  rw [←Nat.cast_min]
  linear_combination hmid

end
end LaguerreDiscriminant
