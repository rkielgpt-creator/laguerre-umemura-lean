module
public import LaguerrePowerExpansion
@[expose] public section
namespace LaguerreDiscriminant
open Finset
noncomputable section
set_option maxHeartbeats 100000

def ratioPower (M N i:ℕ) : ℕ :=
    edgeWidth M N (i+1)-1+2*((M-i-1)*(N-i-1))

def edgeRatioMagnitude (M N i:ℕ) : ℝ :=
    ((i.factorial:ℝ)*((edgeWidth M N (i+1)).factorial:ℝ)*
      ((edgeWidth M N (i+1)-1).factorial:ℝ))^2 /
      (((M+N-i-1).factorial:ℝ)^2*((M-i-1).factorial:ℝ)*((N-i-1).factorial:ℝ))

theorem closedRatio_norm (m n:ℕ) (i:Fin (min (m+1) n)) :
    ‖closedRatio m n i‖=edgeRatioMagnitude (m+1) n i.val := by
  unfold closedRatio edgeRatioMagnitude edgeWidth
  simp only [norm_div,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Complex.norm_natCast]
  have he : m+1+n+1-2*(i.val+1)=m+n-2*i.val := by have := i.isLt;omega
  rw [he,show m+1+n-i.val-1=m+n-i.val by omega,show m+1-i.val-1=m-i.val by omega]

def factorialVector (k:ℕ) (j:ℕ) : ℤ := if j<k then 1 else 0

def edgeExponent (M N i j:ℕ):ℤ :=
    (if j=edgeWidth M N (i+1)-1 then (edgeWidth M N (i+1):ℤ) else 0) +
      (ratioPower M N i:ℤ)*(
        2*factorialVector i j+2*factorialVector (edgeWidth M N (i+1)) j+
        2*factorialVector (edgeWidth M N (i+1)-1) j-
        2*factorialVector (M+N-i-1) j-factorialVector (M-i-1) j-factorialVector (N-i-1) j)

theorem edgeRatioMagnitude_vector (M N i:ℕ) (hi:i<min M N) :
    (edgeWidth M N (i+1):ℝ)^(edgeWidth M N (i+1)) * edgeRatioMagnitude M N i^(ratioPower M N i) =
      powerVector (M+N) (edgeExponent M N i) := by
  let h:=edgeWidth M N (i+1)
  let r:=ratioPower M N i
  have hh : 0<h := edgeWidth_pos (by omega) (by omega)
  have hh' : h≤M+N := by unfold h edgeWidth;omega
  have hrad : radix (h-1)=(h:ℝ) := by unfold radix;rw [show h-1+1=h by omega]
  have h1 := factorial_powerVector (M+N) i (by omega)
  have h2 := factorial_powerVector (M+N) h hh'
  have h3 := factorial_powerVector (M+N) (h-1) (by omega)
  have h4 := factorial_powerVector (M+N) (M+N-i-1) (by omega)
  have h5 := factorial_powerVector (M+N) (M-i-1) (by omega)
  have h6 := factorial_powerVector (M+N) (N-i-1) (by omega)
  have h7 := radix_powerVector (M+N) (h-1) (by omega) (h:ℤ)
  rw [hrad,zpow_natCast] at h7
  change (h:ℝ)^h*edgeRatioMagnitude M N i^r=_
  rw [h7]
  unfold edgeRatioMagnitude
  change _*((((i.factorial:ℝ)*(h.factorial:ℝ)*((h-1).factorial:ℝ))^2)/
    (((M+N-i-1).factorial:ℝ)^2*((M-i-1).factorial:ℝ)*((N-i-1).factorial:ℝ)))^r=_
  rw [h1,h2,h3,h4,h5,h6]
  have hpow (f:ℕ→ℤ) (k:ℕ) : (powerVector (M+N) f)^k=
      powerVector (M+N) (fun j=>f j*(k:ℤ)) := by rw [←zpow_natCast,←powerVector_mul]
  simp only [←powerVector_add,←powerVector_sub,hpow]
  unfold edgeExponent
  congr 1
  funext j
  unfold h r factorialVector
  ring

def totalNumeratorVector (M N:ℕ) (j:ℕ):ℤ :=
  ∑ i∈range (min M N),edgeExponent M N i j

theorem groupedMagnitude_powerVector (m n:ℕ) (hn:0<n) :
    ‖fullGroupProduct (fun k:Fin (min (m+1) n)=>edgeWidth (m+1) n (k.val+1)) (factorialRatios m n)‖ =
      powerVector (m+1+n) (totalNumeratorVector (m+1) n) := by
  rw [factorialRatios_closed m n hn,fullGroupProduct_norm]
  simp_rw [closedRatio_norm,edgeWidth_tail_sum]
  simp only [←Nat.sub_sub]
  change (∏ i:Fin (min (m+1) n),(edgeWidth (m+1) n (i.val+1):ℝ)^(edgeWidth (m+1) n (i.val+1))*
    (edgeRatioMagnitude (m+1) n i.val)^(ratioPower (m+1) n i.val))=_
  have he (i:Fin (min (m+1) n)) := edgeRatioMagnitude_vector (m+1) n i.val i.isLt
  simp_rw [he]
  rw [Fin.prod_univ_eq_prod_range (fun i=>powerVector (m+1+n) (edgeExponent (m+1) n i))]
  rw [powerVector_sum]
  rfl

theorem edgeWeight_cast (M N i:ℕ) (hi:i<min M N) :
    (ratioPower M N i:ℚ)=ratioWeight M N i := by
  unfold ratioPower ratioWeight edgeWidth
  have h : 2*(i+1)≤M+N+1 := by omega
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega : 1≤M+N+1-2*(i+1)),
    Nat.cast_sub h,Nat.cast_sub (by omega : 1≤M-i),Nat.cast_sub (by omega : i≤M),
    Nat.cast_sub (by omega : 1≤N-i),Nat.cast_sub (by omega : i≤N)]
  push_cast
  ring

theorem totalNumeratorVector_cast (M N j:ℕ) (hj:j<M+N) :
    (totalNumeratorVector M N j:ℚ)=literalNumeratorExponent M N (j+1) := by
  unfold totalNumeratorVector literalNumeratorExponent
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  unfold edgeExponent factorialVector
  push_cast
  rw [edgeWeight_cast M N i h]
  have hh : 0<edgeWidth M N (i+1) := edgeWidth_pos (by omega) (by omega)
  have ht : (j=edgeWidth M N (i+1)-1) ↔ edgeWidth M N (i+1)=j+1 := by omega
  simp only [ht]
  simp only [←Nat.succ_le_iff]
  -- Each indicator has the same threshold; normalize signs and casts separately.
  have htwo (P:Prop) [Decidable P] : (2:ℚ)*(if P then 1 else 0)=(if P then 2 else 0) := by
    split_ifs <;> norm_num
  simp_rw [htwo]
  by_cases he : edgeWidth M N (i+1)=j+1
  · simp only [he,if_pos rfl,Nat.cast_add,Nat.cast_one]
  · simp only [if_neg he]


end
end LaguerreDiscriminant
