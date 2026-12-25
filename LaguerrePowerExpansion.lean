module
public import LaguerreNumeratorExponent
@[expose] public section
namespace LaguerreDiscriminant
open Finset
noncomputable section
set_option maxHeartbeats 1000000

def radix (i:ℕ):ℝ := (i+1:ℕ)
theorem radix_ne_zero (i:ℕ) : radix i≠0 := by unfold radix; positivity

def powerVector (L:ℕ) (e:ℕ→ℤ) : ℝ := ∏ i∈range L,(radix i)^(e i)

theorem powerVector_add (L:ℕ) (e f:ℕ→ℤ) :
    powerVector L (fun i=>e i+f i)=powerVector L e*powerVector L f := by
  unfold powerVector
  rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  exact zpow_add₀ (radix_ne_zero i) _ _

theorem powerVector_neg (L:ℕ) (e:ℕ→ℤ) :
    powerVector L (fun i=> -e i)=(powerVector L e)⁻¹ := by
  unfold powerVector
  simp_rw [zpow_neg,Finset.prod_inv_distrib]

theorem powerVector_sub (L:ℕ) (e f:ℕ→ℤ) :
    powerVector L (fun i=>e i-f i)=powerVector L e/powerVector L f := by
  rw [div_eq_mul_inv,←powerVector_neg,←powerVector_add]
  rfl

theorem powerVector_mul (L:ℕ) (e:ℕ→ℤ) (k:ℤ) :
    powerVector L (fun i=>e i*k)=(powerVector L e)^k := by
  unfold powerVector
  simp_rw [zpow_mul,Finset.prod_zpow]

theorem factorial_powerVector (L k:ℕ) (hk:k≤L) :
    (k.factorial:ℝ)=powerVector L (fun i=>if i<k then 1 else 0) := by
  unfold powerVector
  rw [Nat.factorial_eq_prod_range_add_one,Nat.cast_prod]
  have hF : range k=(range L).filter (fun i=>i<k) := by
    ext i
    simp only [Finset.mem_range,Finset.mem_filter]
    omega
  rw [hF,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro i hi
  by_cases h:i<k <;> simp [h,radix]

theorem radix_powerVector (L k:ℕ) (hk:k<L) (e:ℤ) :
    (radix k)^e=powerVector L (fun i=>if i=k then e else 0) := by
  unfold powerVector
  rw [Finset.prod_eq_single k]
  · simp
  · intro i hi hne
    simp [hne]
  · simp [hk]

theorem prod_zpow_sum_real {ι:Type*} (s:Finset ι) {x:ℝ} (hx:x≠0) (f:ι→ℤ) :
    (∏ i∈s,x^(f i))=x^(∑ i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi,Finset.sum_insert hi,ih,zpow_add₀ hx]

theorem powerVector_sum {ι:Type*} (L:ℕ) (s:Finset ι) (f:ι→ℕ→ℤ) :
    (∏ i∈s,powerVector L (f i))=powerVector L (fun j=>∑ i∈s,f i j) := by
  unfold powerVector
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j hj
  exact prod_zpow_sum_real s (radix_ne_zero j) (fun i=>f i j)

end
end LaguerreDiscriminant
