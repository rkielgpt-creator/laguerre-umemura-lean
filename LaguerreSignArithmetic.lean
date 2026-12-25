module
public import LaguerreGroupParity
@[expose] public section
namespace LaguerreDiscriminant
open Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem tri_add (a b:ℕ) : tri (a+b)=tri a+tri b+a*b := by
  have he := Finset.sum_range_add (fun i:ℕ=>i) a b
  have h : (∑ x∈range b,(a+x)) = b*a+tri b := by
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_range_id]
    rfl
  change (∑ i∈range (a+b),i)=(∑ i∈range a,i)+∑ i∈range b,(a+i) at he
  rw [h,Finset.sum_range_id,Finset.sum_range_id,mul_comm b a] at he
  unfold tri at *
  omega

theorem tri_succ (a:ℕ) : tri (a+1)=tri a+a := by rw [tri_add];simp [tri]

theorem parity_tri_product (M N:ℕ) :
    (tri (M*N):Parity)=(M:Parity)*((N/2:ℕ):Parity)+(N:Parity)*((M/2:ℕ):Parity) := by
  let a:=M/2
  let b:=N/2
  have hM : M=2*a+M%2 := by unfold a;omega
  have hN : N=2*b+N%2 := by unfold b;omega
  rw [parity_tri]
  change ((M*N/2:ℕ):Parity)=(M:Parity)*(b:Parity)+(N:Parity)*(a:Parity)
  have he : M*N/2=2*a*b+(M%2)*b+(N%2)*a := by
    have h : M*N=2*(2*a*b+(M%2)*b+(N%2)*a)+(M%2)*(N%2) := by
      conv_lhs=>rw [hM,hN]
      ring
    have hrem : (M%2)*(N%2)<2 := by
      have h1 : M%2=0 ∨ M%2=1 := by omega
      have h2 : N%2=0 ∨ N%2=1 := by omega
      rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> rw [h1,h2] <;> omega
    omega
  rw [he]
  have hm : (M:Parity)=((M%2:ℕ):Parity) := by
    conv_lhs => rw [hM,Nat.cast_add,Nat.cast_mul]
    have h2 : ((2:ℕ):Parity)=0 := by decide
    rw [h2,zero_mul,zero_add]
  have hn : (N:Parity)=((N%2:ℕ):Parity) := by
    conv_lhs => rw [hN,Nat.cast_add,Nat.cast_mul]
    have h2 : ((2:ℕ):Parity)=0 := by decide
    rw [h2,zero_mul,zero_add]
  rw [hm,hn]
  push_cast
  have h2 : (2:Parity)=0 := by decide
  rw [h2]
  ring

def leftSignSum (m n:ℕ) : ℕ := ∑ i∈range m,exceptionalOrder m n (i+1)

theorem leftSignSum_parity_pre (m n:ℕ) :
    (leftSignSum m n:Parity)=∑ i∈range m,((min (i+1) n:ℕ):Parity)*((i+1+n:ℕ):Parity) := by
  unfold leftSignSum
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  unfold exceptionalOrder
  rw [if_pos (by have := Finset.mem_range.mp hi;omega),parity_localOrder]

theorem sum_shifted_id_parity (a:ℕ) :
    (∑ i∈range a,((i+1:ℕ):Parity))=(tri (a+1):Parity) := by
  rw [←Nat.cast_sum]
  have hh := Finset.sum_range_succ' (fun i:ℕ=>i) a
  simp only [add_zero] at hh
  rw [Finset.sum_range_id] at hh
  unfold tri
  exact congrArg (fun x:ℕ=>(x:Parity)) hh.symm

theorem leftSignSum_parity_le (m n:ℕ) (h:m≤n) :
    (leftSignSum m n:Parity)=((n:Parity)+1)*(tri (m+1):Parity) := by
  rw [leftSignSum_parity_pre,←sum_shifted_id_parity,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [min_eq_left (by have := Finset.mem_range.mp hi;omega)]
  push_cast
  have he := parity_square ((i:Parity)+1)
  linear_combination he

theorem leftSignSum_parity_ge (m n:ℕ) (h:n≤m) :
    (leftSignSum m n:Parity)=(tri n:Parity)+(n:Parity)*(tri m:Parity) := by
  rw [leftSignSum_parity_pre]
  have hsplit := Finset.sum_range_add (fun i:ℕ=>((min (i+1) n:ℕ):Parity)*((i+1+n:ℕ):Parity)) n (m-n)
  rw [show n+(m-n)=m by omega] at hsplit
  rw [hsplit]
  have ha : (∑ i∈range n,((min (i+1) n:ℕ):Parity)*((i+1+n:ℕ):Parity)) =
      ((n:Parity)+1)*(tri (n+1):Parity) := by
    rw [←leftSignSum_parity_le n n le_rfl,leftSignSum_parity_pre]
  have hb : (∑ i∈range (m-n),((min (n+i+1) n:ℕ):Parity)*((n+i+1+n:ℕ):Parity)) =
      (n:Parity)*((m-n:ℕ):Parity)+(n:Parity)*(tri (m-n):Parity) := by
    have he (i:ℕ) : ((min (n+i+1) n:ℕ):Parity)*((n+i+1+n:ℕ):Parity)=
        (n:Parity)*((i:Parity)+1) := by
      rw [min_eq_right (by omega)]
      push_cast
      have h2 : (2:Parity)=0 := by decide
      linear_combination (n:Parity)^2*h2
    simp_rw [he,←Finset.mul_sum]
    rw [Finset.sum_add_distrib,←Nat.cast_sum,Finset.sum_range_id,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
    unfold tri
    ring
  rw [ha,hb,tri_succ]
  have hc := tri_add n (m-n)
  rw [show n+(m-n)=m by omega] at hc
  have hc' := congrArg (fun a:ℕ=>(a:Parity)) hc
  push_cast at hc'
  have hq := parity_square (n:Parity)
  have hz (x:Parity) : x+x=0 := parity_sum_double x
  -- Use characteristic two to replace the sum of the two triangular terms.
  rw [show (tri (m-n):Parity)=(tri m:Parity)-(tri n:Parity)-(n:Parity)*((m-n:ℕ):Parity) by linear_combination -hc']
  push_cast
  have h2 : (2:Parity)=0 := by decide
  linear_combination ((1:Parity)-((m-n:ℕ):Parity))*hq + (n:Parity)*h2

end
end LaguerreDiscriminant
