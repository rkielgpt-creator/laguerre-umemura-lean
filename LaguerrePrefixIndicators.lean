module
public import LaguerreMagnitudeGroup
@[expose] public section
namespace LaguerreDiscriminant
open Finset
noncomputable section
set_option maxHeartbeats 1000000

def ratioWeight (M N i:ℕ) : ℚ :=
    2*((M:ℚ)-(i+1:ℚ))*((N:ℚ)-(i+1:ℚ)) + (M+N-2*(i+1:ℚ))

theorem sum_range_prefix {α:Type*} [AddCommMonoid α] (f:ℕ→α) (p k:ℕ) :
    (∑ i ∈ range p, if i<k then f i else 0)=∑ i∈range (min p k),f i := by
  rw [←Finset.sum_filter]
  congr 1
  ext i
  simp [Finset.mem_range,lt_min_iff]

theorem clippedPrefix_nat (M N k:ℕ) :
    clippedPrefix M N k=ratioPrefix M N (min (min M N) k:ℕ) := by
  unfold clippedPrefix
  rw [max_eq_right (by positivity),Nat.cast_min,Nat.cast_min]

theorem ratio_prefix_indicator (M N k:ℕ) :
    (∑ i ∈ range (min M N), if i<k then ratioWeight M N i else 0)=clippedPrefix M N k := by
  rw [sum_range_prefix,clippedPrefix_nat]
  exact ratioPrefix_sum M N (min (min M N) k)

theorem ratio_suffix_indicator (M N k:ℕ) :
    (∑ i∈range (min M N), if k ≤ i then ratioWeight M N i else 0) =
      clippedPrefix M N (min M N:ℕ)-clippedPrefix M N k := by
  have h : (∑ i∈range (min M N), ((if i<k then ratioWeight M N i else 0)+(if k ≤ i then ratioWeight M N i else 0))) =
    ∑ i∈range (min M N), ratioWeight M N i := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hh:i<k <;> simp [hh,not_le_of_gt,le_of_not_gt]
  rw [Finset.sum_add_distrib,ratio_prefix_indicator] at h
  have htot : (∑ i∈range (min M N), ratioWeight M N i)=clippedPrefix M N (min M N:ℕ) := by
    rw [clippedPrefix_nat,min_self]
    exact ratioPrefix_sum M N _
  rw [htot] at h
  linarith

theorem ratioPrefix_midpoint (M N k:ℚ) :
    2*ratioPrefix M N k+2*ratioPrefix M N (k+1)+(M+N-2*k-1)=4*ratioPrefix M N (k+1/2) := by
  unfold ratioPrefix
  ring

theorem even_width_prefix (M N t:ℕ) (ht:0<t) (htS:t≤M+N) :
    (∑ i∈range (min M N), if t≤edgeWidth M N (i+1) then ratioWeight M N i else 0) =
      clippedPrefix M N ((M+N+1-t)/2:ℕ) := by
  rw [←ratio_prefix_indicator]
  apply Finset.sum_congr rfl
  intro i hi
  unfold edgeWidth
  have h : t≤M+N+1-2*(i+1) ↔ i<(M+N+1-t)/2 := by omega
  simp only [h]

theorem odd_width_prefix (M N t:ℕ) (ht:0<t) (htS:t≤M+N) :
    (∑ i∈range (min M N), if t≤edgeWidth M N (i+1)-1 then ratioWeight M N i else 0) =
      clippedPrefix M N ((M+N-t)/2:ℕ) := by
  rw [←ratio_prefix_indicator]
  apply Finset.sum_congr rfl
  intro i hi
  unfold edgeWidth
  have h : t≤M+N+1-2*(i+1)-1 ↔ i<(M+N-t)/2 := by omega
  simp only [h]

theorem width_equal_sum (M N t:ℕ) (ht:0<t) (htS:t≤M+N) :
    (∑ i∈range (min M N), if edgeWidth M N (i+1)=t then (t:ℚ) else 0) =
      if (M+N-t)%2=1 ∧ (M+N-t)/2<min M N then (t:ℚ) else 0 := by
  classical
  let k := (M+N-t)/2
  by_cases h : (M+N-t)%2=1 ∧ k<min M N
  · rw [if_pos h,Finset.sum_eq_single k]
    · rw [if_pos]
      unfold edgeWidth k
      omega
    · intro i hi hik
      rw [if_neg]
      intro he
      unfold k edgeWidth at *
      omega
    · intro hn
      exact (hn (Finset.mem_range.mpr h.2)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i hi
    rw [if_neg]
    intro he
    apply h
    have hi' := Finset.mem_range.mp hi
    unfold edgeWidth at he
    unfold k
    omega

theorem width_prefix_midpoint (M N t:ℕ) (ht:0<t) (htS:t≤M+N) :
    2*clippedPrefix M N ((M+N+1-t)/2:ℕ) +
      2*clippedPrefix M N ((M+N-t)/2:ℕ) +
      (if (M+N-t)%2=1 ∧ (M+N-t)/2<min M N then (t:ℚ) else 0) =
        4*clippedPrefix M N (((M:ℚ)+N-t)/2) := by
  let p := min M N
  let k := (M+N-t)/2
  have hcast : ((M+N-t:ℕ):ℚ)=(M:ℚ)+N-t := by rw [Nat.cast_sub htS,Nat.cast_add]
  by_cases hp:k<p
  · by_cases hpar:(M+N-t)%2=1
    · have h1 : (M+N+1-t)/2=k+1 := by unfold k;omega
      have h2 : (M+N-t:ℕ)=2*k+1 := by unfold k;omega
      have h3 : ((M:ℚ)+N-t)/2=(k:ℚ)+1/2 := by
        rw [←hcast,h2];push_cast;ring
      have ht' : (t:ℚ)=(M:ℚ)+N-2*(k:ℚ)-1 := by
        rw [h2,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hcast
        linarith
      rw [h1,if_pos ⟨hpar,hp⟩,clippedPrefix_nat,clippedPrefix_nat,h3]
      change 2*ratioPrefix M N (min p (k+1):ℕ)+2*ratioPrefix M N (min p k:ℕ)+t =
        4*ratioPrefix M N (min (min (M:ℚ) N) (max 0 ((k:ℚ)+1/2)))
      rw [min_eq_right (by omega : k+1≤p),min_eq_right (by omega : k≤p),max_eq_right (by positivity),
        ←Nat.cast_min,min_eq_right (by
          have hk : ((k+1:ℕ):ℚ)≤(p:ℚ) := by exact_mod_cast (show k+1≤p by omega)
          unfold p at hk
          rw [Nat.cast_add,Nat.cast_one] at hk
          linarith)]
      rw [ht']
      push_cast
      linear_combination ratioPrefix_midpoint M N k
    · have heven : (M+N-t)%2=0 := by omega
      have h1 : (M+N+1-t)/2=k := by unfold k;omega
      have h2 : M+N-t=2*k := by unfold k;omega
      have h3 : ((M:ℚ)+N-t)/2=(k:ℚ) := by rw [←hcast,h2];push_cast;ring
      rw [h1,if_neg (by simp [hpar]),h3]
      ring
  · have h1 : p≤(M+N+1-t)/2 := by unfold k p at *;omega
    have h2 : p≤k := by omega
    have h3 : (p:ℚ)≤((M:ℚ)+N-t)/2 := by
      have hh : 2*p≤M+N-t := by unfold k at h2;omega
      have hh' : ((2*p:ℕ):ℚ)≤((M+N-t:ℕ):ℚ) := by exact_mod_cast hh
      rw [Nat.cast_mul,Nat.cast_ofNat,hcast] at hh'
      linarith
    rw [if_neg (by exact fun hh=>hp hh.2),clippedPrefix_nat,clippedPrefix_nat]
    unfold clippedPrefix
    rw [←Nat.cast_min,max_eq_right (by linarith : 0≤((M:ℚ)+N-t)/2),
      min_eq_left h1,min_eq_left h2,min_eq_left h3]
    ring

end
end LaguerreDiscriminant
