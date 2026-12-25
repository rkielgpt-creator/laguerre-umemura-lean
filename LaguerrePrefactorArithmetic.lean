module
public import LaguerreAllSimplicity
@[expose] public section
namespace LaguerreDiscriminant
noncomputable section
set_option maxHeartbeats 1000000

/-- Prefix sum of the edge-ratio exponents at the common coalescent point. -/
def ratioPrefix (M N k:ℚ) : ℚ := 2*M*N*k-(M+N)*k^2+2*(k^3-k)/3

theorem ratioPrefix_sum (M N:ℚ) (k:ℕ) :
    (∑ i ∈ Finset.range k, (2*(M-(i+1:ℚ))*(N-(i+1:ℚ))+(M+N-2*(i+1:ℚ)))) =
      ratioPrefix M N k := by
  induction k with
  | zero => simp [ratioPrefix]
  | succ k ih =>
    rw [Finset.sum_range_succ,ih]
    unfold ratioPrefix
    push_cast
    ring

def clippedPrefix (M N k:ℚ) : ℚ := ratioPrefix M N (min (min M N) (max 0 k))

/-- Combined radix exponent, after all floor-parity corrections have
cancelled between the two binomial derivative contributions. -/
def numeratorExponent (M N t:ℚ) : ℚ :=
    2*clippedPrefix M N (min M N) - 2*clippedPrefix M N t +
      4*clippedPrefix M N ((M+N-t)/2) -
      2*clippedPrefix M N (M+N-t) -
      clippedPrefix M N (M-t) - clippedPrefix M N (N-t)

def distanceExponent (M N t:ℚ) : ℚ :=
    exponent (max (max 0 (M-t)) N-1) (min (max 0 (M-t)) N) +
    exponent (max (max 0 (N-t)) M-1) (min (max 0 (N-t)) M)

def simplifiedExponent (M N t:ℚ) : ℚ :=
    t*(min (min t M) (min N (M+N-t)))^2 -
      2*t*(max 0 (M-t))*(max 0 (N-t))

theorem numeratorExponent_symm (M N t:ℚ) : numeratorExponent M N t=numeratorExponent N M t := by
  unfold numeratorExponent clippedPrefix ratioPrefix
  simp only [min_comm M N, add_comm M N, mul_comm M N]
  ring

theorem distanceExponent_symm (M N t:ℚ) : distanceExponent M N t=distanceExponent N M t := by
  unfold distanceExponent
  ring

theorem simplifiedExponent_symm (M N t:ℚ) : simplifiedExponent M N t=simplifiedExponent N M t := by
  unfold simplifiedExponent
  have h : min (min t M) (min N (M+N-t))=min (min t N) (min M (N+M-t)) := by
    rw [add_comm N M]
    ac_rfl
  rw [h]
  ring

theorem prefactor_exponents_arithmetic_le (M N t:ℚ) (hM:0≤M) (hMN:M≤N)
    (ht:0≤t) (ht2:t≤M+N) :
    numeratorExponent M N t-distanceExponent M N t=simplifiedExponent M N t := by
  unfold numeratorExponent distanceExponent simplifiedExponent clippedPrefix ratioPrefix exponent
  have hL : max 0 (M-t) ≤ M := max_le hM (by linarith)
  have hS : 0≤M+N-t := by linarith
  have hhalf : 0≤(M+N-t)/2 := by linarith
  simp only [min_eq_left hMN,max_eq_right hM,min_self,max_eq_right ht,max_eq_right hS,
      max_eq_right hhalf,min_eq_right hL,min_eq_left (le_trans hL hMN),
      max_eq_right (le_trans hL hMN)]
  have hm1 : min M t = if t≤M then t else M := by
    by_cases h:t≤M
    · rw [if_pos h,min_eq_right h]
    · rw [if_neg h,min_eq_left (by linarith)]
  have hm2 : min M ((M+N-t)/2) = if t≤N-M then M else (M+N-t)/2 := by
    by_cases h:t≤N-M
    · rw [if_pos h,min_eq_left (by linarith)]
    · rw [if_neg h,min_eq_right (by linarith)]
  have hm3 : min M (M+N-t) = if t≤N then M else M+N-t := by
    by_cases h:t≤N
    · rw [if_pos h,min_eq_left (by linarith)]
    · rw [if_neg h,min_eq_right (by linarith)]
  have hm4 : max 0 (M-t) = if t≤M then M-t else 0 := by
    by_cases h:t≤M
    · rw [if_pos h,max_eq_right (by linarith)]
    · rw [if_neg h,max_eq_left (by linarith)]
  have hm5 : max 0 (N-t) = if t≤N then N-t else 0 := by
    by_cases h:t≤N
    · rw [if_pos h,max_eq_right (by linarith)]
    · rw [if_neg h,max_eq_left (by linarith)]
  have hm6 : min M (max 0 (N-t)) = if t≤N-M then M else max 0 (N-t) := by
    by_cases h:t≤N-M
    · rw [if_pos h,min_eq_left (le_trans (by linarith : M≤N-t) (le_max_right _ _))]
    · rw [if_neg h,min_eq_right (max_le hM (by linarith))]
  have hm7 : max (max 0 (N-t)) M = if t≤N-M then N-t else M := by
    by_cases h:t≤N-M
    · rw [if_pos h,max_eq_right (by linarith : 0≤N-t),max_eq_left (by linarith)]
    · rw [if_neg h,max_eq_right (max_le hM (by linarith))]
  have hm8 : min (min t M) (min N (M+N-t)) = if t≤M then t else if t≤N then M else M+N-t := by
    by_cases h:t≤M
    · rw [if_pos h,min_eq_left h,min_eq_left (by linarith : N≤M+N-t),min_eq_left (by linarith)]
    · rw [if_neg h,min_eq_right (by linarith : M≤t),min_eq_right (by linarith : M+N-t≤N),hm3]
  rw [hm8,hm1,hm2,hm3,hm6,hm7,min_comm (max 0 (N-t)) M,hm6,hm4,hm5]
  split_ifs <;> try ring
  all_goals exfalso; linarith


theorem prefactor_exponents_arithmetic (M N t:ℚ) (hM:0≤M) (hN:0≤N)
    (ht:0≤t) (ht2:t≤M+N) :
    numeratorExponent M N t-distanceExponent M N t=simplifiedExponent M N t := by
  by_cases h:M≤N
  · exact prefactor_exponents_arithmetic_le M N t hM h ht ht2
  · rw [numeratorExponent_symm M N,distanceExponent_symm M N,simplifiedExponent_symm M N]
    exact prefactor_exponents_arithmetic_le N M t hN (by linarith) ht (by linarith)

end
end LaguerreDiscriminant
