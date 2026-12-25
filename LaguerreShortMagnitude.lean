module
public import LaguerreMagnitudeExpansion
public import LaguerreDistanceMagnitude
@[expose] public section
namespace LaguerreDiscriminant
open Finset
noncomputable section
set_option maxHeartbeats 1000000

def shortExponent (M N t:ℕ) : ℤ :=
    ((t*(min (min t M) (min N (M+N-t)))^2:ℕ):ℤ) -
      ((2*t*(M-t)*(N-t):ℕ):ℤ)

theorem nat_sub_cast_max (a b:ℕ) : ((a-b:ℕ):ℚ)=max 0 ((a:ℚ)-b) := by
  by_cases h:b≤a
  · have hr : (b:ℚ)≤a := by exact_mod_cast h
    rw [Nat.cast_sub h,max_eq_right (sub_nonneg.mpr hr)]
  · have hr : (a:ℚ)≤b := by exact_mod_cast (show a≤b by omega)
    rw [Nat.sub_eq_zero_of_le (by omega : a≤b),Nat.cast_zero,max_eq_left (sub_nonpos.mpr hr)]

theorem shortExponent_cast (M N t:ℕ) (ht:t≤M+N) :
    (shortExponent M N t:ℚ)=simplifiedExponent M N t := by
  unfold shortExponent simplifiedExponent
  push_cast
  rw [Nat.cast_sub ht,nat_sub_cast_max,nat_sub_cast_max]
  push_cast
  ring

theorem numerator_minus_distance_vector (m n j:ℕ) (hj:j<m+1+n) :
    totalNumeratorVector (m+1) n j - literalDistanceExponent m n (j+1) =
      shortExponent (m+1) n (j+1) := by
  apply Int.cast_injective (α:=ℚ)
  rw [Int.cast_sub,totalNumeratorVector_cast _ _ _ hj,
    literalNumeratorExponent_eq _ _ _ (by omega) (by omega),literalDistanceExponent_cast _ _ _ (by omega),
    shortExponent_cast _ _ _ (by omega)]
  exact prefactor_exponents_arithmetic (m+1:ℕ) n (j+1:ℕ) (by positivity) (by positivity)
    (by positivity) (by exact_mod_cast (show j+1≤m+1+n by omega))

theorem fullGroup_quotient_norm_short (m n:ℕ) (hn:0<n) :
    ‖fullGroupProduct (fun i:Fin (min (m+1) n)=>edgeWidth (m+1) n (i.val+1)) (factorialRatios m n) /
        otherExceptionalProduct m n (-(m+1:ℂ))‖ =
      powerVector (m+1+n) (fun j=>shortExponent (m+1) n (j+1)) := by
  rw [norm_div,groupedMagnitude_powerVector m n hn,otherExceptionalProduct_norm m n hn,←powerVector_sub]
  unfold powerVector
  apply Finset.prod_congr rfl
  intro j hj
  dsimp only
  rw [numerator_minus_distance_vector m n j (Finset.mem_range.mp hj)]

theorem laguerre_leadingCoeff_norm_short (m n:ℕ) (hn:0<n) :
    ‖(laguerreResultantBi m n).leadingCoeff‖ =
      ‖(laguerreT m n 0).leadingCoeff‖^(n*(m+1)+(n*(m+1)-1)) *
        powerVector (m+1+n) (fun j=>shortExponent (m+1) n (j+1)) := by
  rw [laguerre_factorial_prefactor m n hn,mul_div_assoc,norm_mul,norm_pow,fullGroup_quotient_norm_short m n hn]

end
end LaguerreDiscriminant
