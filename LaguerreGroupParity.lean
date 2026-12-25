module
public import LaguerreParityArithmetic
@[expose] public section
namespace LaguerreDiscriminant
open Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem parity_sum_double (x:Parity) : x+x=0 := by
  have h := congrArg (fun z:Parity=>z*x) (show (2:Parity)=0 by decide)
  simpa [two_mul] using h

theorem parity_sum_fin (p:ℕ) :
    (∑ i:Fin p,(i.val:Parity))=(tri p:Parity) := by
  rw [Fin.sum_univ_eq_sum_range (fun i:ℕ=>(i:Parity)),←Nat.cast_sum,Finset.sum_range_id]
  rfl

theorem parity_count_lt {p:ℕ} (i:Fin p) :
    (∑ j:Fin p,if j < i then (1:Parity) else 0)=(i.val:Parity) := by
  change (∑ j:Fin p,if j.val < i.val then (1:Parity) else 0)=_
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>if j < i.val then (1:Parity) else 0),sum_range_prefix,
    min_eq_right (by have := i.isLt;omega)]
  simp

theorem groupSignSum_parity (M N:ℕ) (hM:0<M) (hN:0<N) :
    (groupSignSum M N:Parity)=
      (((M+N-1:ℕ):Parity)-1)*((N:Parity)*((min M N:ℕ):Parity)+(tri (min M N):Parity)) +
      ((M+N-1:ℕ):Parity)*(tri (min M N):Parity) := by
  classical
  let p:=min M N
  let H:Parity:=((M+N-1:ℕ):Parity)
  let h : Fin p→ℕ := fun i=>edgeWidth M N (i.val+1)
  let e : Fin p→ℕ := fun i=>h i+1+N+i.val+1
  let d : Fin p→Fin p→Parity := fun i j=>if i=j then (H-1)*((N:Parity)+(i.val:Parity)) else 0
  let u : Fin p→Fin p→Parity := fun i j=>if i < j then (e i:Parity)*(h j:Parity) else 0
  let c : Fin p→Fin p→Parity := fun i j=>if j < i then H else 0
  have he (i:Fin p) : (h i:Parity)=H := parity_edgeWidth M N i
  have hh (i j:Fin p) : (groupSign M N i j:Parity)=d i j+u i j+u j i+c i j := by
    rcases lt_trichotomy i j with hij|hij|hij
    · unfold groupSign d u c e h
      simp only [if_neg (ne_of_lt hij),if_pos hij,if_neg (not_lt_of_ge hij.le),Nat.cast_mul, zero_add,add_zero]
    · subst j
      unfold d u c
      simp only [if_pos rfl,if_true,lt_irrefl,if_false,add_zero]
      rw [parity_group_diag,Nat.cast_sub (by exact edgeWidth_pos (by have := i.isLt;omega) (by have := i.isLt;omega))]
      change ((h i:Parity)-1)*_=(H-1)*_
      rw [he]
    · unfold groupSign d u c
      simp only [if_neg (ne_of_gt hij),if_pos hij,if_neg (not_lt_of_ge hij.le),Nat.cast_add,Nat.cast_mul,zero_add,add_zero]
      have hi : (edgeWidth M N (i.val+1):Parity)=H := he i
      have hj : (edgeWidth M N (j.val+1):Parity)=H := he j
      simp only [e,h,Nat.cast_add,Nat.cast_one,hi,hj]
      linear_combination parity_square H
  unfold groupSignSum
  rw [Nat.cast_sum]
  simp_rw [Nat.cast_sum,hh]
  repeat' rw [Finset.sum_add_distrib]
  simp_rw [Finset.sum_add_distrib]
  have hu : (∑ i:Fin p,∑ j:Fin p,u j i)=∑ i:Fin p,∑ j:Fin p,u i j := by rw [Finset.sum_comm]
  have hd (i:Fin p) : (∑ j:Fin p,d i j)=(H-1)*((N:Parity)+(i.val:Parity)) := by
    unfold d
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hne
      simp [Ne.symm hne]
    · simp
  have hc (i:Fin p) : (∑ j:Fin p,c i j)=H*(i.val:Parity) := by
    unfold c
    rw [←parity_count_lt i,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases h:j < i <;> simp [h]
  change (∑ i:Fin p,∑ j:Fin p,d i j)+(∑ i:Fin p,∑ j:Fin p,u i j)+(∑ i:Fin p,∑ j:Fin p,u j i)+(∑ i:Fin p,∑ j:Fin p,c i j)=_
  have hd' : (∑ i:Fin p,∑ j:Fin p,d i j)=∑ i:Fin p,(H-1)*((N:Parity)+(i.val:Parity)) :=
    Finset.sum_congr rfl (fun i _=>hd i)
  have hc' : (∑ i:Fin p,∑ j:Fin p,c i j)=∑ i:Fin p,H*(i.val:Parity) :=
    Finset.sum_congr rfl (fun i _=>hc i)
  rw [hd',hc',hu]
  rw [←Finset.mul_sum,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    parity_sum_fin]
  change (H-1)*((p:Parity)*(N:Parity)+(tri p:Parity))+_+_+H*(tri p:Parity)=_
  have hz : (∑ i:Fin p,∑ j:Fin p,u i j)+(∑ i:Fin p,∑ j:Fin p,u i j)=0 := parity_sum_double _
  rw [show (H-1)*((p:Parity)*(N:Parity)+(tri p:Parity))+
      (∑ i:Fin p,∑ j:Fin p,u i j)+(∑ i:Fin p,∑ j:Fin p,u i j)+H*(tri p:Parity)=
      (H-1)*((p:Parity)*(N:Parity)+(tri p:Parity))+((∑ i:Fin p,∑ j:Fin p,u i j)+(∑ i:Fin p,∑ j:Fin p,u i j))+H*(tri p:Parity) by ring,
    hz,add_zero]
  unfold H p
  ring

end
end LaguerreDiscriminant
