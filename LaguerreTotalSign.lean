module
public import LaguerreSignArithmetic
@[expose] public section
namespace LaguerreDiscriminant
open Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem parity_left_group_le (x y z:Parity) :
    ((x+y-1)*(y*(x+1)+z)+(x+y)*z)+((y+1)*z)=y*z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl

theorem parity_left_group_ge (x y z w:Parity) :
    ((x+y-1)*(y*y+z)+(x+y)*z)+(z+y*w)=y*(w+x) := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> fin_cases w <;> rfl

theorem signGroupLeft (m n:ℕ) (hn:0<n) :
    (groupSignSum (m+1) n:Parity)+(leftSignSum m n:Parity) =
      (n:Parity)*(tri (m+1):Parity) := by
  rw [groupSignSum_parity _ _ (by omega) hn]
  rw [show m+1+n-1=m+n by omega,Nat.cast_add]
  by_cases h:m<n
  · rw [min_eq_left (by omega : m+1≤n),leftSignSum_parity_le m n (by omega)]
    push_cast
    exact parity_left_group_le m n (tri (m+1))
  · rw [min_eq_right (by omega : n≤m+1),leftSignSum_parity_ge m n (by omega),tri_succ]
    push_cast
    exact parity_left_group_ge m n (tri n) (tri m)

theorem totalDiscriminantSign (m n:ℕ) (hn:0<n) :
    (tri (n*(m+1))+groupSignSum (m+1) n+leftSignSum m n) ≡ (m+1)*(n/2) [MOD 2] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ 2).mp
  push_cast
  rw [show n*(m+1)=(m+1)*n by ring,parity_tri_product]
  -- regroup signed components before taking the product parity
  have h := signGroupLeft m n hn
  have hh := parity_tri (m+1)
  change ((m+1:ℕ):Parity)*((n/2:ℕ):Parity)+(n:Parity)*(((m+1)/2:ℕ):Parity)+
       (groupSignSum (m+1) n:Parity)+(leftSignSum m n:Parity)=_
  rw [show ((m+1:ℕ):Parity)*((n/2:ℕ):Parity)+(n:Parity)*(((m+1)/2:ℕ):Parity)+
       (groupSignSum (m+1) n:Parity)+(leftSignSum m n:Parity)=
       ((m+1:ℕ):Parity)*((n/2:ℕ):Parity)+((n:Parity)*(((m+1)/2:ℕ):Parity)+
         ((groupSignSum (m+1) n:Parity)+(leftSignSum m n:Parity))) by ring]
  rw [h,hh,parity_sum_double,add_zero]
  push_cast
  rfl

theorem neg_one_pow_modEq {a b:ℕ} (h:a≡b [MOD 2]) : (-1:ℂ)^a=(-1:ℂ)^b := by
  have ha : (-1:ℂ)^a=(-1:ℂ)^(a%2) := by
    conv_lhs => rw [←Nat.mod_add_div a 2,pow_add,pow_mul]
    norm_num
  have hb : (-1:ℂ)^b=(-1:ℂ)^(b%2) := by
    conv_lhs => rw [←Nat.mod_add_div b 2,pow_add,pow_mul]
    norm_num
  rw [ha,hb]
  exact congrArg (fun k:ℕ=>(-1:ℂ)^k) h

end
end LaguerreDiscriminant
