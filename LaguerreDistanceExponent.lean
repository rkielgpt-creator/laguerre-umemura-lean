module
public import LaguerrePowerExpansion
@[expose] public section
namespace LaguerreDiscriminant
open Finset
noncomputable section
set_option maxHeartbeats 1000000

def literalDistanceExponent (m n t:ℕ) : ℤ :=
    (if t<m+1 then (exceptionalOrder m n (m+1-t):ℤ) else 0) +
      (if t<n then (exceptionalOrder m n (m+1+t):ℤ) else 0)

theorem literalDistanceExponent_cast (m n t:ℕ) (ht:0<t) :
    (literalDistanceExponent m n t:ℚ)=distanceExponent (m+1:ℕ) n t := by
  unfold literalDistanceExponent distanceExponent
  push_cast
  have hL :
    (if t<m+1 then (exceptionalOrder m n (m+1-t):ℚ) else 0)=
      exponent (max (max 0 ((m:ℚ)+1-t)) n-1) (min (max 0 ((m:ℚ)+1-t)) n) := by
    by_cases h:t<m+1
    · rw [if_pos h]
      unfold exceptionalOrder
      rw [if_pos (by omega),localOrderNat_cast]
      have hq : (t:ℚ)<m+1 := by exact_mod_cast h
      rw [show max 0 ((m:ℚ)+1-t)=(m:ℚ)+1-t by exact max_eq_right (by linarith),Nat.cast_sub (by omega : t≤m+1)]
      push_cast
      rfl
    · rw [if_neg h]
      have ht' : (m:ℚ)+1≤t := by exact_mod_cast (show m+1≤t by omega)
      rw [max_eq_left (sub_nonpos.mpr ht'),min_eq_left (by positivity)]
      simp [exponent]
  have hR :
    (if t<n then (exceptionalOrder m n (m+1+t):ℚ) else 0)=
      exponent (max (max 0 ((n:ℚ)-t)) ((m:ℚ)+1)-1) (min (max 0 ((n:ℚ)-t)) ((m:ℚ)+1)) := by
    by_cases h:t<n
    · rw [if_pos h]
      unfold exceptionalOrder
      rw [if_neg (by omega),show m+n+1-(m+1+t)=n-t by omega,localOrderNat_cast]
      have ht' : (t:ℚ)<n := by exact_mod_cast h
      rw [show max 0 ((n:ℚ)-t)=(n:ℚ)-t by exact max_eq_right (by linarith),Nat.cast_sub (by omega : t≤n)]
      push_cast
      rfl
    · rw [if_neg h]
      have ht' : (n:ℚ)≤t := by exact_mod_cast (show n≤t by omega)
      rw [max_eq_left (sub_nonpos.mpr ht'),min_eq_left (by positivity)]
      simp [exponent]
  rw [hL,hR]

end
end LaguerreDiscriminant
