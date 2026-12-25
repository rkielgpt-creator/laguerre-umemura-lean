module
public import LaguerreExponent
@[expose] public section
namespace LaguerreDiscriminant
open Finset
noncomputable section

/-- The lexicographically minimal exponent list with exactly r entries below j. -/
def minExponent (j r i : ℕ) := if i<r then i else j+i-r

theorem ordered_gap (q : ℕ→ℕ) (n : ℕ)
    (hinc : ∀ i, i+1<n → q i<q (i+1)) (i k : ℕ) (h : i+k<n) :
    q i+k≤q (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : i+k<n := by omega
    have hh := ih hk
    have hstep := hinc (i+k) (by omega)
    rw [show i+(k+1)=i+k+1 by omega]
    omega

/-- The minimizing list in (3.12) is pointwise minimal, even before imposing
the additional Pascal admissibility inequalities. -/
theorem minExponent_le (q : ℕ→ℕ) (n j r : ℕ)
    (hinc : ∀ i, i+1<n → q i<q (i+1))
    (hthreshold : ∀ i<n, (q i<j ↔ i<r)) :
    ∀ i<n, minExponent j r i≤q i := by
  intro i hi
  unfold minExponent
  split
  · have hh := ordered_gap q n hinc 0 i (by omega)
    simp only [zero_add] at hh
    omega
  · rename_i hir
    have hr : r<n := by omega
    have hqr : j≤q r := by
      have hh := hthreshold r hr
      omega
    have hstep := ordered_gap q n hinc r (i-r) (by omega)
    rw [show r+(i-r)=i by omega] at hstep
    omega

theorem minExponent_min_sum (q : ℕ→ℕ) (n j r : ℕ)
    (hinc : ∀ i, i+1<n → q i<q (i+1))
    (hthreshold : ∀ i<n, (q i<j ↔ i<r)) :
    (∑ i ∈ range n, minExponent j r i)≤∑ i ∈ range n, q i := by
  apply sum_le_sum
  intro i hi
  exact minExponent_le q n j r hinc hthreshold i (mem_range.mp hi)

theorem minExponent_unique (q : ℕ→ℕ) (n j r : ℕ)
    (hinc : ∀ i, i+1<n → q i<q (i+1))
    (hthreshold : ∀ i<n, (q i<j ↔ i<r))
    (hsum : (∑ i ∈ range n, minExponent j r i)=∑ i ∈ range n, q i) :
    ∀ i<n, q i=minExponent j r i := by
  intro i hi
  have hh := (Finset.sum_eq_sum_iff_of_le (fun a ha => minExponent_le q n j r hinc hthreshold a (mem_range.mp ha))).mp hsum
  exact (hh i (mem_range.mpr hi)).symm

theorem minExponent_threshold (j r i : ℕ) (hrj : r≤j) :
    minExponent j r i<j ↔ i<r := by
  unfold minExponent
  split <;> omega

theorem minExponent_strict (j r : ℕ) (hrj : r≤j) (i : ℕ) :
    minExponent j r i<minExponent j r (i+1) := by
  unfold minExponent
  split <;> split <;> omega

/-- The unique least exponent list is admissible for the Pascal minor
condition qᵢ ≤ m+i+1 when j≤m+1, using zero-based indices. -/
theorem minExponent_pascal_admissible {m j r : ℕ} (hj : j≤m+1) (i : ℕ) :
    minExponent j r i≤m+i+1 := by
  unfold minExponent
  split <;> omega

theorem sum_index_rat (n : ℕ) :
    (∑ i ∈ range n, (i:ℚ))=(n:ℚ)*(n-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

theorem sum_minExponent (j r k : ℕ) (hrj : r≤j) :
    (∑ i ∈ range (r+k), (minExponent j r i:ℚ))=
      ((r+k:ℚ)*(r+k-1))/2+(j-r:ℚ)*k := by
  induction k with
  | zero =>
    simp only [add_zero,Nat.cast_zero,mul_zero,add_zero]
    rw [show (∑ i ∈ range r, (minExponent j r i:ℚ))=(∑ i ∈ range r,(i:ℚ)) by
      apply sum_congr rfl
      intro i hi
      simp [minExponent,mem_range.mp hi],sum_index_rat]
  | succ k ih =>
    rw [show r+(k+1)=r+k+1 by omega,sum_range_succ,ih]
    have hh : ¬r+k<r := by omega
    have hh' : r≤j+(r+k) := by omega
    simp only [minExponent,if_neg hh,Nat.cast_sub hh',Nat.cast_add,Nat.cast_succ]
    ring

/-- Equation (3.13) for the exponent at the unique minimal admissible list. -/
theorem minExponent_newton_vertex {n j r : ℕ} (hrn : r≤n) (hrj : r≤j) :
    (∑ i ∈ range n, (minExponent j r i:ℚ))-(n:ℚ)*(n-1)/2 =
      (j-r:ℚ)*(n-r:ℚ) := by
  have h := sum_minExponent j r (n-r) hrj
  rw [Nat.add_sub_of_le hrn] at h
  rw [Nat.cast_sub hrn] at h
  rw [h]
  ring

end
end LaguerreDiscriminant
