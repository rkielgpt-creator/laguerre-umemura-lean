module
public import LaguerreUmemuraSeries
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

theorem sum_range_even_only (f : ℕ→ℂ) (h : ∀ l,f (2*l+1)=0) (j : ℕ) :
    (∑ l ∈ range (2*j+2),f l)=∑ l ∈ range (j+1),f (2*l) := by
  induction j with
  | zero => simp [sum_range_succ,h 0]
  | succ j ih =>
    rw [show 2*(j+1)+2=(2*j+2)+1+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
    rw [show 2*j+2+1=2*(j+1)+1 by omega,h (j+1)]
    simp only [show 2*j+2=2*(j+1) by omega,add_zero,sum_range_succ]

theorem reflect_sign (x q u : ℕ) (h : x+q=2*u+1) :
    (-1:ℂ)^x=(-1:ℂ)^(q+1) := by
  apply mul_right_cancel₀ (pow_ne_zero (q+1) (by norm_num : (-1:ℂ)≠0))
  rw [←pow_add,←pow_add,show x+(q+1)=2*(u+1) by omega,
    show q+1+(q+1)=2*(q+1) by omega,pow_mul,pow_mul]
  norm_num

theorem signedLaguerreReflect (a z : ℂ) (j q : ℕ) :
    (signedLaguerre ((2*j+1:ℕ)-(q:ℤ)) (-a-2)).eval (-z) =
      (-1:ℂ)^(q+1) *
        ∑ l ∈ range (j+1), PowerSeries.coeff (2*l) (paritySeries a z) *
          (signedLaguerre ((2*(j-l)+1:ℕ)-(q:ℤ)) a).eval z := by
  by_cases h : q≤2*j+1
  · let k:=2*j+1-q
    have hk : ((2*j+1:ℕ):ℤ)-q=(k:ℤ) := by dsimp [k]; omega
    rw [hk,signedLaguerre_nat]
    have hconv := congrArg (PowerSeries.coeff k) (ordinaryLaguerreSeries_reflect a z)
    rw [ordinaryLaguerreSeries_coeff,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hconv
    simp only [PowerSeries.coeff_rescale,ordinaryLaguerreSeries_coeff,smul_eq_mul] at hconv
    let f : ℕ→ℂ := fun l=>PowerSeries.coeff l (paritySeries a z) *
      if l≤k then (-1:ℂ)^(k-l)*(laguerre (k-l) a).eval z else 0
    have hc : (laguerre k (-a-2)).eval (-z)=∑ l∈range (k+1),f l := by
      rw [hconv]
      apply Finset.sum_congr rfl
      intro l hl
      simp [f,show l≤k by simpa only [Finset.mem_range] using Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)]
    have he : (∑ l∈range (k+1),f l)=∑ l∈range (2*j+2),f l := by
      apply Finset.sum_subset (Finset.range_mono (by dsimp [k]; omega))
      intro l hl hn
      have hlt : ¬l≤k := by simp [Finset.mem_range] at hn; omega
      simp [f,hlt]
    rw [hc,he,sum_range_even_only f (fun l=>by simp [f,paritySeries_coeff_odd a z _ (by use l)])]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    have hjl : l≤j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    by_cases hle : 2*l≤k
    · have hz : ((2*(j-l)+1:ℕ):ℤ)-q=((k-2*l:ℕ):ℤ) := by dsimp [k] at *; omega
      have hp : k-2*l+q=2*(j-l)+1 := by dsimp [k] at *; omega
      simp only [f,if_pos hle,hz,signedLaguerre_nat,reflect_sign _ _ _ hp]
      ring
    · have hz : ((2*(j-l)+1:ℕ):ℤ)-q<0 := by dsimp [k] at *; omega
      rw [signedLaguerre_neg a hz]; simp [f,hle]
  · rw [signedLaguerre_neg _ (by omega),eval_zero]; symm; rw [mul_eq_zero]
    right
    apply Finset.sum_eq_zero
    intro l hl
    have hz : ((2*(j-l)+1:ℕ):ℤ)-q<0 := by omega
    rw [signedLaguerre_neg a hz]; simp

end
end LaguerreDiscriminant
