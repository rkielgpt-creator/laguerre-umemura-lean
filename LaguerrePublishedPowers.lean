module
public import LaguerrePublishedCompact
@[expose] public section
namespace LaguerreDiscriminant
open Finset
noncomputable section
set_option maxHeartbeats 1000000

def powerBaseExponent (M N t:ℕ) : ℕ := t*(min (min t M) (min N (M+N-t)))^2
def powerCorrection (M N t:ℕ) : ℕ := 2*t*(M-t)*(N-t)

theorem compactPowerVector_split (m n:ℕ) :
    powerVector (m+1+n) (fun j=>shortExponent (m+1) n (j+1)) =
      (∏ i∈range (m+n), radix i ^ powerBaseExponent (m+1) n (i+1)) /
        (∏ i∈range (min m n), radix i ^ powerCorrection (m+1) n (i+1)) := by
  unfold shortExponent
  change powerVector (m+1+n) (fun j=>(powerBaseExponent (m+1) n (j+1):ℤ)-
      (powerCorrection (m+1) n (j+1):ℤ))=_
  rw [powerVector_sub]
  unfold powerVector
  simp_rw [zpow_natCast]
  congr 1
  · rw [show m+1+n=m+n+1 by omega,Finset.prod_range_succ]
    have hz : powerBaseExponent (m+1) n (m+n+1)=0 := by
      unfold powerBaseExponent
      rw [show m+1+n-(m+n+1)=0 by omega,min_eq_right (Nat.zero_le _),min_eq_right (Nat.zero_le _)]
      simp
    rw [hz,pow_zero,mul_one]
  · rw [prod_range_pad _ _ _ (by omega : min m n ≤ m+1+n)]
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h:i<min m n
    · simp [h]
    · rw [if_neg h]
      have hzero : powerCorrection (m+1) n (i+1)=0 := by
        unfold powerCorrection
        have hh : m  ≤  i ∨ n  ≤  i := by omega
        rcases hh with hh|hh
        · rw [Nat.sub_eq_zero_of_le (by omega : m+1 ≤ i+1)]
          simp
        · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ i+1)]
          simp
      rw [hzero,pow_zero]

theorem powerBase_ge_first (m n i:ℕ) (h:m<n) (hi:i<m) :
    powerBaseExponent (m+1) n (i+1)=(i+1)^3 := by
  unfold powerBaseExponent
  rw [min_eq_left (by omega : i+1 ≤ m+1),min_eq_left (by omega : n ≤ m+1+n-(i+1)),min_eq_left (by omega : i+1 ≤ n)]
  ring

theorem powerBase_ge_middle (m n i:ℕ) (h:m<n) (hi:i<n-m) :
    powerBaseExponent (m+1) n (m+i+1)=(m+i+1)*(m+1)^2 := by
  unfold powerBaseExponent
  rw [min_eq_right (by omega : m+1 ≤ m+i+1),min_eq_left (by omega : m+1 ≤ min n (m+1+n-(m+i+1)))]
  
theorem powerBase_ge_right (m n i:ℕ) (h:m<n) (hi:i<m) :
    powerBaseExponent (m+1) n (n+i+1)=(n+i+1)*(m-i)^2 := by
  unfold powerBaseExponent
  rw [show m+1+n-(n+i+1)=m-i by omega,
    min_eq_right (by omega : m+1 ≤ n+i+1),min_eq_right (by omega : m-i ≤ n),min_eq_right (by omega : m-i ≤ m+1)]

theorem powerBase_le_first (m n i:ℕ) (h:n ≤ m) (hi:i<n) :
    powerBaseExponent (m+1) n (i+1)=(i+1)^3 := by
  unfold powerBaseExponent
  rw [min_eq_left (by omega : i+1 ≤ m+1),min_eq_left (by omega : n ≤ m+1+n-(i+1)),min_eq_left (by omega : i+1 ≤ n)]
  ring

theorem powerBase_le_middle (m n i:ℕ) (h:n ≤ m) (hi:i<m-n) :
    powerBaseExponent (m+1) n (n+i+1)=(n+i+1)*n^2 := by
  unfold powerBaseExponent
  rw [min_eq_left (by omega : n+i+1 ≤ m+1),min_eq_left (by omega : n ≤ m+1+n-(n+i+1)),min_eq_right (by omega : n ≤ n+i+1)]

theorem powerBase_le_right (m n i:ℕ) (h:n ≤ m) (hi:i<n) :
    powerBaseExponent (m+1) n (m+i+1)=(m+i+1)*(n-i)^2 := by
  unfold powerBaseExponent
  rw [show m+1+n-(m+i+1)=n-i by omega,
    min_eq_right (by omega : m+1 ≤ m+i+1),min_eq_right (by omega : n-i ≤ n),min_eq_right (by omega : n-i ≤ m+1)]

theorem powerCorrection_eq (m n i:ℕ) :
    powerCorrection (m+1) n (i+1)=2*(i+1)*(m-i)*(n-i-1) := by
  unfold powerCorrection
  rw [show m+1-(i+1)=m-i by omega,show n-(i+1)=n-i-1 by omega]

/-- Exactly the three numerator blocks and the reciprocal correction
printed in (1.5). The exponents use natural indices rather than an
integer-power negative exponent notation. -/
theorem compactPower_n_ge_m (m n:ℕ) (h:m<n) :
    powerVector (m+1+n) (fun j=>shortExponent (m+1) n (j+1)) =
      ((∏ i∈range m,radix i ^ ((i+1)^3)) *
       (∏ i∈range (n-m),radix (m+i)^((m+i+1)*(m+1)^2)) *
       (∏ i∈range m,radix (n+i)^((n+i+1)*(m-i)^2))) /
      (∏ i∈range m,radix i ^ (2*(i+1)*(m-i)*(n-i-1))) := by
  rw [compactPowerVector_split,min_eq_left (by omega : m ≤ n)]
  congr 1
  · rw [show m+n=n+m by omega,Finset.prod_range_add _ n m,
      show n=m+(n-m) by omega,Finset.prod_range_add _ m (n-m)]
    have h1 : (∏ i∈range m,radix i ^ powerBaseExponent (m+1) n (i+1)) =
        ∏ i∈range m,radix i ^ ((i+1)^3) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [powerBase_ge_first m n i h (Finset.mem_range.mp hi)]
    have h2 : (∏ i∈range (n-m),radix (m+i)^powerBaseExponent (m+1) n (m+i+1)) =
        ∏ i∈range (n-m),radix (m+i)^((m+i+1)*(m+1)^2) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [powerBase_ge_middle m n i h (Finset.mem_range.mp hi)]
    have h3 : (∏ i∈range m,radix (n+i)^powerBaseExponent (m+1) n (n+i+1)) =
        ∏ i∈range m,radix (n+i)^((n+i+1)*(m-i)^2) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [powerBase_ge_right m n i h (Finset.mem_range.mp hi)]
    rw [show m+(n-m)=n by omega,h1,h2,h3]
  · simp_rw [powerCorrection_eq]

theorem compactPower_n_le_m (m n:ℕ) (h:n ≤ m) :
    powerVector (m+1+n) (fun j=>shortExponent (m+1) n (j+1)) =
      ((∏ i∈range n,radix i ^ ((i+1)^3)) *
       (∏ i∈range (m-n),radix (n+i)^((n+i+1)*n^2)) *
       (∏ i∈range n,radix (m+i)^((m+i+1)*(n-i)^2))) /
      (∏ i∈range n,radix i ^ (2*(i+1)*(m-i)*(n-i-1))) := by
  rw [compactPowerVector_split,min_eq_right h]
  congr 1
  · rw [Finset.prod_range_add _ m n,show m=n+(m-n) by omega,Finset.prod_range_add _ n (m-n)]
    have h1 : (∏ i∈range n,radix i ^ powerBaseExponent (m+1) n (i+1)) =
        ∏ i∈range n,radix i ^ ((i+1)^3) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [powerBase_le_first m n i h (Finset.mem_range.mp hi)]
    have h2 : (∏ i∈range (m-n),radix (n+i)^powerBaseExponent (m+1) n (n+i+1)) =
        ∏ i∈range (m-n),radix (n+i)^((n+i+1)*n^2) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [powerBase_le_middle m n i h (Finset.mem_range.mp hi)]
    have h3 : (∏ i∈range n,radix (m+i)^powerBaseExponent (m+1) n (m+i+1)) =
        ∏ i∈range n,radix (m+i)^((m+i+1)*(n-i)^2) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [powerBase_le_right m n i h (Finset.mem_range.mp hi)]
    rw [show n+(m-n)=m by omega,h1,h2,h3]
  · simp_rw [powerCorrection_eq]

end
end LaguerreDiscriminant
