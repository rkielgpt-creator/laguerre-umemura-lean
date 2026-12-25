module
public import LaguerreDistanceExponent
@[expose] public section
namespace LaguerreDiscriminant
open Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem prod_range_pad {α:Type*} [CommMonoid α] (f:ℕ→α) (k L:ℕ) (hk:k≤L) :
    (∏ i∈range k,f i)=∏ i∈range L,if i<k then f i else 1 := by
  rw [←Finset.prod_filter]
  congr 1
  ext i
  simp only [Finset.mem_range,Finset.mem_filter]
  omega

theorem otherExceptionalProduct_norm (m n:ℕ) (hn:0<n) :
    ‖otherExceptionalProduct m n (-(m+1:ℂ))‖ =
      powerVector (m+1+n) (fun j=>literalDistanceExponent m n (j+1)) := by
  classical
  unfold otherExceptionalProduct
  rw [norm_prod]
  simp_rw [norm_pow]
  let f := fun i:ℕ=>‖-(m+1:ℂ)+((i+1:ℕ):ℂ)‖^(exceptionalOrder m n (i+1))
  change (∏ i∈(range (m+n)).erase m,f i)=_
  have hsplit : (range (m+n)).erase m=(range (m+n)).filter (fun i=>i≠m) := by ext i;simp [and_comm]
  rw [hsplit,Finset.prod_filter,Finset.prod_range_add]
  have hL : (∏ i∈range m, if i≠m then f i else 1)=
      ∏ j∈range m,radix j ^ (exceptionalOrder m n (m-j)) := by
    rw [←Finset.prod_range_reflect (fun i=>if i≠m then f i else 1)]
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [if_pos (by omega)]
    unfold f radix
    rw [show m-1-i+1=m-i by omega,Nat.cast_sub (by omega : i≤m)]
    have he : -(m+1:ℂ)+((m:ℂ)-i)=-((i+1:ℕ):ℂ) := by push_cast;ring
    rw [he,norm_neg,Complex.norm_natCast]
  have hR : (∏ i∈range n, if m+i≠m then f (m+i) else 1)=
      ∏ j∈range (n-1),radix j ^ (exceptionalOrder m n (m+1+(j+1))) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [Finset.prod_range_succ']
    simp only [add_zero,ne_eq,not_true_eq_false,if_false,one_mul,mul_one,Nat.succ_sub_one]
    apply Finset.prod_congr rfl
    intro i hi
    rw [if_pos (by omega)]
    unfold f radix
    have he : -(m+1:ℂ)+((m+(i+1)+1:ℕ):ℂ)=((i+1:ℕ):ℂ) := by push_cast;ring
    rw [he,Complex.norm_natCast,show m+(i+1)+1=m+1+(i+1) by omega]
  rw [hL,hR]
  have hL' := prod_range_pad (fun j=>radix j ^ (exceptionalOrder m n (m-j))) m (m+1+n) (by omega)
  have hR' := prod_range_pad (fun j=>radix j ^ (exceptionalOrder m n (m+1+(j+1)))) (n-1) (m+1+n) (by omega)
  rw [hL',hR',←Finset.prod_mul_distrib]
  unfold powerVector
  apply Finset.prod_congr rfl
  intro i hi
  unfold literalDistanceExponent
  rw [zpow_add₀ (radix_ne_zero i)]
  have hlt : i<m ↔ i+1<m+1 := by omega
  have hr : i<n-1 ↔ i+1<n := by omega
  simp only [hlt,hr]
  by_cases h1:i+1<m+1 <;> by_cases h2:i+1<n
  all_goals simp [h1,h2,zpow_natCast,show m+1-(i+1)=m-i by omega]

end
end LaguerreDiscriminant
