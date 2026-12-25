module
public import LaguerreVandermondeAppend
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem factorial_complex_nonzero (n:ℕ) : (n.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n

theorem ascending_product (a k:ℕ) (ha:0<a) :
    (∏ i∈range k, ((a+i:ℕ):ℂ)) = ((a+k-1:ℕ).factorial:ℂ)/((a-1:ℕ).factorial:ℂ) := by
  induction k with
  | zero => rw [Finset.prod_range_zero,Nat.add_zero,div_self (factorial_complex_nonzero (a-1))]
  | succ k ih =>
    rw [Finset.prod_range_succ,ih,show a+(k+1)-1=a+k by omega,
      show a+k=(a+k-1)+1 by omega,Nat.factorial_succ]
    push_cast
    field_simp [factorial_complex_nonzero]

theorem descending_product (a k:ℕ) (hk:k≤a) :
    (∏ i∈range k, ((a-i:ℕ):ℂ)) = (a.factorial:ℂ)/((a-k).factorial:ℂ) := by
  rw [←Finset.prod_range_reflect (fun i:ℕ=>((a-i:ℕ):ℂ))]
  have h : (∏ i∈range k,((a-(k-1-i):ℕ):ℂ)) =
        ∏ i∈range k,((a-k+1+i:ℕ):ℂ) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    congr 1
    omega
  rw [h,ascending_product (a-k+1) k (by omega),show a-k+1+k-1=a by omega,show a-k+1-1=a-k by omega]

theorem common_max_product (M n t:ℕ) (hM:t<M) (ht:t≤n) :
    (∏ i:Fin n, (((M+n-t:ℕ):ℂ)-(minExponent M t i.val:ℂ))) =
      ((M+n-t).factorial:ℂ)/((M+n-2*t).factorial:ℂ)*((n-t).factorial:ℂ) := by
  rw [Fin.prod_univ_eq_prod_range (fun i=>((M+n-t:ℕ):ℂ)-(minExponent M t i:ℂ))]
  have hsplit := Finset.prod_range_add (fun i=>((M+n-t:ℕ):ℂ)-(minExponent M t i:ℂ)) t (n-t)
  rw [show t+(n-t)=n by omega] at hsplit
  rw [hsplit]
  have h1 : (∏ i∈range t, (((M+n-t:ℕ):ℂ)-(minExponent M t i:ℂ))) =
      ∏ i∈range t,((M+n-t-i:ℕ):ℂ) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hip := Finset.mem_range.mp hi
    unfold minExponent
    rw [if_pos hip,Nat.cast_sub (show i≤M+n-t by omega)]
  have h2 : (∏ i∈range (n-t), (((M+n-t:ℕ):ℂ)-(minExponent M t (t+i):ℂ))) =
      ∏ i∈range (n-t),((n-t-i:ℕ):ℂ) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hip := Finset.mem_range.mp hi
    unfold minExponent
    rw [if_neg (by omega),show M+(t+i)-t=M+i by omega,
      Nat.cast_sub (show i≤n-t by omega),Nat.cast_sub ht,
      Nat.cast_sub (show t≤M+n by omega)]
    push_cast
    ring
  rw [h1,h2,descending_product _ _ (by omega),descending_product _ _ (by omega),
    show M+n-t-t=M+n-2*t by omega,Nat.sub_self,Nat.factorial_zero,Nat.cast_one,div_one]

theorem common_min_product (M n t:ℕ) (hM:t<M) (ht:t≤n) :
    (∏ i:Fin n, ((t:ℂ)-(minExponent M t i.val:ℂ))) =
      (t.factorial:ℂ)*(-1:ℂ)^(n-t)*((M+n-2*t-1).factorial:ℂ)/((M-t-1).factorial:ℂ) := by
  rw [Fin.prod_univ_eq_prod_range (fun i=>(t:ℂ)-(minExponent M t i:ℂ))]
  conv_lhs => rw [show n=t+(n-t) by omega,Finset.prod_range_add]
  have h1 : (∏ i∈range t,((t:ℂ)-(minExponent M t i:ℂ))) =
      ∏ i∈range t,((t-i:ℕ):ℂ) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hip := Finset.mem_range.mp hi
    unfold minExponent
    rw [if_pos hip,Nat.cast_sub (by omega)]
  have h2 : (∏ i∈range (n-t),((t:ℂ)-(minExponent M t (t+i):ℂ))) =
      ∏ i∈range (n-t),(-1:ℂ)*((M-t+i:ℕ):ℂ) := by
    apply Finset.prod_congr rfl
    intro i hi
    unfold minExponent
    rw [if_neg (by omega),show M+(t+i)-t=M+i by omega]
    push_cast [Nat.cast_sub (by omega : t≤M)]
    ring
  rw [h1,h2,descending_product _ _ (by omega),Nat.sub_self,Nat.factorial_zero,Nat.cast_one,div_one,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_range,ascending_product _ _ (by omega),
    show M-t+(n-t)-1=M+n-2*t-1 by omega]
  ring

end
end LaguerreDiscriminant
