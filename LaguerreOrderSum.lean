module
public import LaguerreLocalOrder
public import LaguerreExponent
@[expose] public section
namespace LaguerreDiscriminant
open Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem localOrderNat_cast (J N : ℕ) :
    (localOrderNat J N:ℚ)=exponent ((max J N:ℚ)-1) (min J N) := by
  unfold localOrderNat
  have hsum : min J N ≤ ∑ k : Fin (min J N), (2*k.val+1)*edgeWidth J N (k.val+1) := by
    calc
      min J N = ∑ k : Fin (min J N), (1:ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k hk
        have hpos : 0 < edgeWidth J N (k.val+1) := edgeWidth_pos
          (by have := k.isLt; omega) (by have := k.isLt; omega)
        exact Nat.mul_pos (by omega) hpos
  rw [Nat.cast_sub hsum, Nat.cast_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (((2*k+1)*edgeWidth J N (k+1):ℕ):ℚ))]
  rw [←Nat.cast_max, ←Nat.cast_min, ←local_discriminant_exponent]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  have hr' := Finset.mem_range.mp hr
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  unfold edgeWidth
  rw [Nat.cast_sub (by omega)]
  push_cast
  have hh := min_add_max J N
  have hh' := congrArg (fun x:ℕ => (x:ℚ)) hh
  push_cast at hh'
  ring_nf at hh' ⊢
  nlinarith [congrArg (fun v:ℚ => (2*(r:ℚ)+1)*v) hh']

def exceptionalOrder (m n j:ℕ) : ℕ :=
  if j≤m+1 then localOrderNat j n else localOrderNat (m+n+1-j) (m+1)

theorem exceptionalOrder_lower {m n j : ℕ} (hn : 0<n) (hj : j≤m+n+1) :
    exceptionalOrder m n j ≤ (laguerreResultantBi m n).rootMultiplicity (-(j:ℂ)) := by
  unfold exceptionalOrder
  split
  · exact laguerre_firstRegime_order_lower hn ‹_›
  · exact laguerre_secondRegime_order_lower hn (by omega) hj

theorem order_cast_n_ge_m_left (m k i : ℕ) (hi:i<m) :
    (exceptionalOrder m (m+k) (i+1):ℚ)=exponent ((m+k:ℚ)-1) (i+1:ℚ) := by
  unfold exceptionalOrder
  rw [if_pos (by omega), localOrderNat_cast, ←Nat.cast_max, ←Nat.cast_min, max_eq_right (by omega), min_eq_left (by omega)]
  push_cast
  rfl

theorem order_cast_n_ge_m_middle (m k i : ℕ) (hi:i<k) :
    (exceptionalOrder m (m+k) (m+i+1):ℚ)=exponent ((m+k:ℚ)-1-i) (m+1:ℚ) := by
  unfold exceptionalOrder
  by_cases hz:i=0
  · subst i
    simp only [add_zero, Nat.le_refl, if_true]
    rw [localOrderNat_cast, ←Nat.cast_max, ←Nat.cast_min, max_eq_right (by omega), min_eq_left (by omega)]
    push_cast
    ring_nf
  · rw [if_neg (by omega), localOrderNat_cast, ←Nat.cast_max, ←Nat.cast_min, max_eq_left (by omega), min_eq_right (by omega)]
    have h : m+(m+k)+1-(m+i+1)=m+k-i := by omega
    rw [h,Nat.cast_sub (by omega)]
    push_cast
    ring_nf

theorem order_cast_n_ge_m_right (m k i : ℕ) (hi:i<m) (hk:0<k) :
    (exceptionalOrder m (m+k) (m+k+i+1):ℚ)=exponent (m:ℚ) (m-i:ℕ) := by
  unfold exceptionalOrder
  rw [if_neg (by omega), localOrderNat_cast, ←Nat.cast_max, ←Nat.cast_min, max_eq_right (by omega), min_eq_left (by omega)]
  have h : m+(m+k)+1-(m+k+i+1)=m-i := by omega
  rw [h]
  push_cast
  ring_nf

theorem order_cast_n_le_m_left (n k i : ℕ) (hi:i<n) :
    (exceptionalOrder (n+k) n (i+1):ℚ)=exponent ((n:ℚ)-1) (i+1:ℚ) := by
  unfold exceptionalOrder
  rw [if_pos (by omega), localOrderNat_cast, ←Nat.cast_max, ←Nat.cast_min, max_eq_right (by omega), min_eq_left (by omega)]
  push_cast
  rfl

theorem order_cast_n_le_m_middle (n k i : ℕ) (hi:i<k) :
    (exceptionalOrder (n+k) n (n+i+1):ℚ)=exponent ((n:ℚ)+i) (n:ℚ) := by
  unfold exceptionalOrder
  rw [if_pos (by omega), localOrderNat_cast, ←Nat.cast_max, ←Nat.cast_min, max_eq_left (by omega), min_eq_right (by omega)]
  push_cast
  ring_nf

theorem order_cast_n_le_m_right (n k i : ℕ) (hi:i<n) :
    (exceptionalOrder (n+k) n (n+k+i+1):ℚ)=exponent (n+k:ℚ) (n-i:ℕ) := by
  unfold exceptionalOrder
  by_cases hz:i=0
  · subst i
    simp only [add_zero, Nat.le_refl, if_true, Nat.sub_zero]
    rw [localOrderNat_cast, ←Nat.cast_max, ←Nat.cast_min, max_eq_left (by omega), min_eq_right (by omega)]
    push_cast
    ring_nf
  · rw [if_neg (by omega), localOrderNat_cast, ←Nat.cast_max, ←Nat.cast_min, max_eq_right (by omega), min_eq_left (by omega)]
    have h : n+k+n+1-(n+k+i+1)=n-i := by omega
    rw [h]
    push_cast
    ring_nf

theorem reflect_Rise (a:ℚ) (p:ℕ) :
    (∑ i ∈ range p, exponent a (p-i:ℕ)) = sumRise a p := by
  unfold sumRise
  rw [←Finset.sum_range_reflect (fun i:ℕ => exponent a (i+1:ℚ)) p]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have h : p-i=p-1-i+1 := by omega
  rw [h,Nat.cast_add,Nat.cast_one]

theorem exceptionalOrder_sum_ge (m k:ℕ) (hk:0<k) :
    (∑ i ∈ range (m+(m+k)), (exceptionalOrder m (m+k) (i+1):ℚ)) =
      ((m+k:ℚ)*(m+1))*((m+k:ℚ)*(m+1)-1)/2 := by
  rw [show m+(m+k)=m+k+m by omega, Finset.sum_range_add _ (m+k) m, Finset.sum_range_add _ m k]
  have h1 : (∑ i ∈ range m, (exceptionalOrder m (m+k) (i+1):ℚ)) =
      sumRise ((m+k:ℚ)-1) m := by
    apply Finset.sum_congr rfl
    intro i hi
    exact order_cast_n_ge_m_left m k i (Finset.mem_range.mp hi)
  have h2 : (∑ i ∈ range k, (exceptionalOrder m (m+k) (m+i+1):ℚ)) =
      sumDownA ((m+k:ℚ)-1) (m+1) k := by
    apply Finset.sum_congr rfl
    intro i hi
    exact order_cast_n_ge_m_middle m k i (Finset.mem_range.mp hi)
  have h3 : (∑ i ∈ range m, (exceptionalOrder m (m+k) (m+k+i+1):ℚ)) =
      sumRise m m := by
    rw [←reflect_Rise]
    apply Finset.sum_congr rfl
    intro i hi
    exact order_cast_n_ge_m_right m k i (Finset.mem_range.mp hi) hk
  rw [h1,h2,h3]
  exact degree_sum_n_ge_m m k

theorem exceptionalOrder_sum_le (n k:ℕ) :
    (∑ i ∈ range ((n+k)+n), (exceptionalOrder (n+k) n (i+1):ℚ)) =
      ((n:ℚ)*(n+k+1))*((n:ℚ)*(n+k+1)-1)/2 := by
  rw [Finset.sum_range_add _ (n+k) n, Finset.sum_range_add _ n k]
  have h1 : (∑ i ∈ range n, (exceptionalOrder (n+k) n (i+1):ℚ)) =
      sumRise ((n:ℚ)-1) n := by
    apply Finset.sum_congr rfl
    intro i hi
    exact order_cast_n_le_m_left n k i (Finset.mem_range.mp hi)
  have h2 : (∑ i ∈ range k, (exceptionalOrder (n+k) n (n+i+1):ℚ)) =
      sumUpA n n k := by
    apply Finset.sum_congr rfl
    intro i hi
    exact order_cast_n_le_m_middle n k i (Finset.mem_range.mp hi)
  have h3 : (∑ i ∈ range n, (exceptionalOrder (n+k) n (n+k+i+1):ℚ)) =
      sumRise (n+k:ℚ) n := by
    rw [←reflect_Rise]
    apply Finset.sum_congr rfl
    intro i hi
    exact order_cast_n_le_m_right n k i (Finset.mem_range.mp hi)
  rw [h1,h2,h3]
  exact degree_sum_n_le_m n k

theorem exceptionalOrder_sum (m n:ℕ) (hn:0<n) :
    2*(∑ i ∈ range (m+n), exceptionalOrder m n (i+1)) = (n*(m+1))*(n*(m+1)-1) := by
  have hd : 1 ≤ n*(m+1) := Nat.mul_pos hn (by omega)
  apply Nat.cast_injective (R:=ℚ)
  rw [Nat.cast_mul,Nat.cast_sum,Nat.cast_mul,Nat.cast_sub hd]
  push_cast
  by_cases h : n≤m
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [exceptionalOrder_sum_le]
    push_cast
    ring
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show m≤n by omega)
    have hpos : 0<k := by omega
    subst n
    rw [exceptionalOrder_sum_ge m k hpos]
    push_cast
    ring

end
end LaguerreDiscriminant
