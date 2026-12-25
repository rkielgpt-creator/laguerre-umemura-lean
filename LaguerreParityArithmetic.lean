module
public import LaguerreSignedProduct
public import Mathlib.Data.ZMod.Basic
@[expose] public section
namespace LaguerreDiscriminant
open Finset
noncomputable section
set_option maxHeartbeats 1000000

abbrev Parity := ZMod 2

def tri (n:ℕ):ℕ := n*(n-1)/2

theorem tri_even (k:ℕ) : tri (2*k)=k*(2*k-1) := by
  unfold tri
  rw [show 2*k*(2*k-1)=2*(k*(2*k-1)) by ring]
  omega

theorem tri_odd (k:ℕ) : tri (2*k+1)=k*(2*k+1) := by
  unfold tri
  rw [show 2*k+1-1=2*k by omega,show (2*k+1)*(2*k)=2*(k*(2*k+1)) by ring]
  omega

theorem parity_tri (n:ℕ) : (tri n:Parity)=(n/2:ℕ) := by
  let k:=n/2
  by_cases h:n%2=0
  · have hn:n=2*k := by unfold k;omega
    rw [hn,tri_even,show 2*k/2=k by omega]
    by_cases hk:k=0
    · simp [hk]
    · rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤2*k),Nat.cast_mul]
      have h2 : (2:Parity)=0 := by decide
      rw [show ((2:ℕ):Parity)=2 by rfl,h2,zero_mul]
      ring_nf
      have hchar : (-1:Parity)=1 := by decide
      rw [←neg_one_mul,hchar,one_mul]
  · have hn:n=2*k+1 := by unfold k;omega
    rw [hn,tri_odd,show (2*k+1)/2=k by omega]
    push_cast
    have h2 : (2:Parity)=0 := by decide
    rw [h2]
    ring

theorem parity_square (x:Parity) : x^2=x := by fin_cases x <;> rfl

theorem parity_neg (x:Parity) : -x=x := by fin_cases x <;> rfl

theorem parity_localOrder (J N:ℕ) :
    (localOrderNat J N:Parity)=((min J N:ℕ):Parity)*((J+N:ℕ):Parity) := by
  unfold localOrderNat
  have hsum : min J N≤∑ k:Fin (min J N), (2*k.val+1)*edgeWidth J N (k.val+1) := by
    calc
      _ = ∑ k:Fin (min J N),(1:ℕ) := by simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k hk
        exact Nat.mul_pos (by omega) (edgeWidth_pos (by have := k.isLt;omega) (by have := k.isLt;omega))
  rw [Nat.cast_sub hsum,Nat.cast_sum]
  have he (k:Fin (min J N)) :
      (((2*k.val+1)*edgeWidth J N (k.val+1):ℕ):Parity)=((J+N+1:ℕ):Parity) := by
    unfold edgeWidth
    have hh : 2*(k.val+1)≤J+N+1 := by have := k.isLt;omega
    rw [Nat.cast_mul,Nat.cast_sub hh]
    push_cast
    have h2 : (2:Parity)=0 := by decide
    rw [h2]
    ring
  simp_rw [he]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem parity_edgeWidth (M N:ℕ) (i:Fin (min M N)) :
    (edgeWidth M N (i.val+1):Parity)=((M+N-1:ℕ):Parity) := by
  unfold edgeWidth
  have hh : 2*(i.val+1)≤M+N+1 := by have := i.isLt;omega
  have h1 : 1≤M+N := by have := i.isLt;omega
  rw [Nat.cast_sub hh,Nat.cast_sub h1]
  push_cast
  have h2 : (2:Parity)=0 := by decide
  rw [h2,zero_mul,sub_zero]
  have hneg : (-(1:Parity))=1 := by decide
  rw [sub_eq_add_neg,hneg]

theorem parity_group_diag (M N:ℕ) (i:Fin (min M N)) :
    (groupSign M N i i:Parity)=
      ((edgeWidth M N (i.val+1)-1:ℕ):Parity)*((N:Parity)+(i.val:Parity)) := by
  unfold groupSign
  simp only [if_pos rfl,if_true]
  have hh : 1≤edgeWidth M N (i.val+1) := edgeWidth_pos
    (by have := i.isLt;omega) (by have := i.isLt;omega)
  rw [Nat.cast_mul,Nat.cast_sub hh]
  push_cast
  have he : ((edgeWidth M N (i.val+1):ℕ):Parity)^2=(edgeWidth M N (i.val+1):Parity) := parity_square _
  have h2 : (2:Parity)=0 := by decide
  linear_combination he + ((edgeWidth M N (i.val+1):Parity)-1)*h2

end
end LaguerreDiscriminant
