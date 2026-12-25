module
public import LaguerreMasudaAugment
public import Mathlib.Algebra.Group.ForwardDiff
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

theorem signedLaguerre_fwd_down (a z : ℂ) (d : ℤ) (r : ℕ) (x : ℤ) :
    ((fwdDiff (1:ℤ))^[r]) (fun y=>(signedLaguerre (d-y) a).eval z) x =
      (-1:ℂ)^r*(signedLaguerre (d-x) (a-r)).eval z := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply',fwdDiff,ih,ih]
    rw [show d-(x+1)=d-x-1 by ring]
    have hp:=signedLaguerre_pascal_eval (d-x) (a-r-1) z
    rw [show a-r-1+1=a-r by ring] at hp
    rw [Nat.cast_succ,show a-(r+1:ℂ)=a-r-1 by ring,pow_succ]
    linear_combination ((-1:ℂ)^r)*hp

theorem signedLaguerre_fwd_up (a z : ℂ) (d : ℤ) (r : ℕ) (x : ℤ) :
    ((fwdDiff (1:ℤ))^[r]) (fun y=>(signedLaguerre (d+y) a).eval z) x =
      (signedLaguerre (d+x+r) (a-r)).eval z := by
  induction r generalizing x with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply',fwdDiff,ih,ih,Nat.cast_succ]
    have hp:=signedLaguerre_pascal_eval (d+x+r+1) (a-r-1) z
    rw [show a-r-1+1=a-r by ring,
      show d+x+r+1-1=d+x+r by ring] at hp
    rw [show d+(x+1)+r=d+x+r+1 by ring,
      show d+x+(r+1)=d+x+r+1 by ring,
      show a-((r+1:ℕ):ℂ)=a-r-1 by push_cast; ring]
    exact hp.symm

/-- Exact all-order alternating-binomial contiguity in the decreasing degree
row of (B.5). -/
theorem signedLaguerre_binomial_down (a z : ℂ) (d : ℤ) (r : ℕ) :
    (∑ i∈range (r+1),(-1:ℂ)^(r-i)*(r.choose i:ℂ)*
      (signedLaguerre (d-i) a).eval z) =
      (-1:ℂ)^r*(signedLaguerre d (a-r)).eval z := by
  have h:=signedLaguerre_fwd_down a z d r 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  simpa [zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using h

/-- Exact all-order alternating-binomial contiguity in the increasing degree
row of (B.5). -/
theorem signedLaguerre_binomial_up (a z : ℂ) (d : ℤ) (r : ℕ) :
    (∑ i∈range (r+1),(-1:ℂ)^(r-i)*(r.choose i:ℂ)*
      (signedLaguerre (d+i) a).eval z) =
      (signedLaguerre (d+r) (a-r)).eval z := by
  have h:=signedLaguerre_fwd_up a z d r 0
  rw [fwdDiff_iter_eq_sum_shift] at h
  simpa [zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one] using h

def forwardMixRaw (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j=>if j.val ≤ i.val then
    (-1:ℂ)^(k-1-j.val-(i.val-j.val))*((k-1-j.val).choose (i.val-j.val):ℂ) else 0

def forwardColSign {k : ℕ} (j : Fin k) : ℂ := (-1:ℂ)^(k-1-j.val)

theorem forwardMixRaw_det (k : ℕ) :
    (forwardMixRaw k).det = ∏ j : Fin k,forwardColSign j := by
  have ht : (forwardMixRaw k).IsLowerTriangular := by
    intro i j hij
    have hh : i.val < j.val := hij
    simp [forwardMixRaw,show ¬ j ≤ i from not_le.mpr hij]
  rw [Matrix.det_of_isLowerTriangular _ ht]
  simp [forwardMixRaw,forwardColSign]

theorem forwardMixRaw_times_sign_det (k : ℕ) :
    (forwardMixRaw k*diagonal forwardColSign).det=1 := by
  rw [Matrix.det_mul,forwardMixRaw_det,Matrix.det_diagonal,←Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  unfold forwardColSign
  rw [←mul_pow]
  norm_num

theorem forwardSum {k : ℕ} (j : Fin k) (p b : ℕ→ℂ) :
    (∑ i : Fin k,p i.val*(if j.val ≤ i.val then b (i.val-j.val) else 0)) =
      ∑ l∈range (k-j.val),b l*p (j.val+l) := by
  let f : ℕ→ℂ := fun i=>p i*(if j.val ≤ i then b (i-j.val) else 0)
  change (∑ i : Fin k,f i.val)=_
  rw [Fin.sum_univ_eq_sum_range f,←Finset.sum_range_add_sum_Ico f j.isLt.le]
  have hz : (∑ i∈range j.val,f i)=0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [f,not_le.mpr (Finset.mem_range.mp hi)]
  rw [hz,zero_add,Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro l hl
  simp [f]
  ring

/-- The precise all-column finite-difference variant (B.5). -/
def masudaForward (m n : ℕ) (a z : ℂ) :
    Matrix (Fin (m+n)) (Fin (m+n)) ℂ :=
  Matrix.of fun i j=>if i.val<m then
    (signedLaguerre ((2*i.val+1:ℕ)-(j.val:ℕ):ℤ) (a-(m+n-1-j.val:ℕ))).eval (-z/2)
  else (-1:ℂ)^(m+n-1-j.val)*
    (signedLaguerre ((n:ℤ)-m-2*(i.val-m:ℕ)+(m+n-1:ℕ)) (a-(m+n-1-j.val:ℕ))).eval (z/2)

theorem masudaForward_matrix (m n : ℕ) (a z : ℂ) :
    masudaForward m n a z =
      (masudaMatrix m n a z*forwardMixRaw (m+n))*diagonal forwardColSign := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  let r:=m+n-1-j.val
  have hr : m+n-j.val=r+1 := by dsimp [r]; have := j.isLt; omega
  change _ = (∑ x : Fin (m+n),masudaMatrix m n a z i x*
    (if j.val ≤ x.val then (-1:ℂ)^(r-(x.val-j.val))*(r.choose (x.val-j.val):ℂ) else 0))*
      forwardColSign j
  by_cases hi : i.val<m
  · simp only [masudaForward,masudaMatrix,Matrix.of_apply,if_pos hi]
    have hsum := forwardSum j (fun l=>(signedLaguerre ((2*i.val+1:ℕ)-(l:ℕ):ℤ) a).eval (-z/2))
      (fun l=>(-1:ℂ)^(r-l)*(r.choose l:ℂ))
    rw [hsum,hr]
    simp only [Nat.cast_add]
    have he : (∑ l∈range (r+1),(-1:ℂ)^(r-l)*(r.choose l:ℂ)*
        (signedLaguerre (((2*i.val+1:ℕ)-(j.val:ℕ):ℤ)-(l:ℕ)) a).eval (-z/2)) =
        (-1:ℂ)^r*(signedLaguerre ((2*i.val+1:ℕ)-(j.val:ℕ):ℤ) (a-r)).eval (-z/2) :=
      signedLaguerre_binomial_down a (-z/2) ((2*i.val+1:ℕ)-(j.val:ℕ):ℤ) r
    -- Reassociate the signed integer degree before using the scalar lemma.
    simp only [←sub_sub] at *
    push_cast at he ⊢
    rw [he]
    unfold forwardColSign
    change _ = ((-1:ℂ)^r * _) * (-1:ℂ)^r
    rw [mul_right_comm,←mul_pow]
    norm_num
    rfl
  · simp only [masudaForward,masudaMatrix,Matrix.of_apply,if_neg hi]
    have hsum := forwardSum j (fun l=>(signedLaguerre ((n:ℤ)-m-2*(i.val-m:ℕ)+l) a).eval (z/2))
      (fun l=>(-1:ℂ)^(r-l)*(r.choose l:ℂ))
    rw [hsum,hr]
    simp only [Nat.cast_add,←add_assoc]
    rw [signedLaguerre_binomial_up a (z/2) ((n:ℤ)-m-2*(i.val-m:ℕ)+j.val) r]
    unfold forwardColSign
    have he : ((j.val:ℤ)+(r:ℤ))=(m+n-1:ℕ) := by dsimp [r]; have := j.isLt; omega
    rw [add_assoc,he,mul_comm]

theorem masudaForward_det (m n : ℕ) (a z : ℂ) :
    (masudaForward m n a z).det=(masudaMatrix m n a z).det := by
  rw [masudaForward_matrix,Matrix.mul_assoc,Matrix.det_mul,forwardMixRaw_times_sign_det,mul_one]

end
end LaguerreDiscriminant
