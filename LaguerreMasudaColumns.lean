module
public import LaguerreUmemuraContiguity
public import LaguerreJacobiBorder
public import LaguerreUmemuraDetReflect
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

/-- The literal determinant (Masuda--Ohta--Kajiwara (4.3)); parameter a is
their generating-series exponent r minus one and z is their variable 2x. -/
def masudaMatrix (m n : ℕ) (a z : ℂ) :
    Matrix (Fin (m+n)) (Fin (m+n)) ℂ :=
  Matrix.of fun i j=>if i.val<m then
    (signedLaguerre ((2*i.val+1:ℕ)-(j.val:ℕ):ℤ) a).eval (-z/2)
  else (signedLaguerre ((n:ℤ)-m-2*(i.val-m:ℕ)+j.val) a).eval (z/2)

def backwardDifference (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j=>(if i=j then 1 else 0)-(if i.val+1=j.val then 1 else 0)

theorem backwardDifference_det (k : ℕ) : (backwardDifference k).det=1 := by
  have ht : (backwardDifference k).IsUpperTriangular := by
    intro i j hij
    have hne : i≠j := hij.ne'
    have hh : j.val < i.val := hij
    have hbad : i.val+1≠j.val := by omega
    simp [backwardDifference,hne,hbad]
  rw [Matrix.det_of_isUpperTriangular ht]
  simp [backwardDifference]

theorem backwardDifference_apply {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) (i j : Fin k) :
    (M*backwardDifference k) i j =
      M i j - (if h : 0<j.val then M i ⟨j.val-1,by omega⟩ else 0) := by
  classical
  rw [Matrix.mul_apply]
  simp only [backwardDifference,Matrix.of_apply,mul_sub,Finset.sum_sub_distrib]
  have hd : (∑ x : Fin k,M i x*(if x=j then 1 else 0))=M i j := by simp
  rw [hd]
  by_cases hj : 0<j.val
  · rw [dif_pos hj]
    let l : Fin k:=⟨j.val-1,by omega⟩
    have he : l.val+1=j.val := by dsimp [l]; omega
    rw [Finset.sum_eq_single l]
    · simp [he,l]
    · intro b hb hbl
      have hne : b.val+1≠j.val := by
        intro h
        apply hbl
        exact Fin.ext (by dsimp [l]; omega)
      simp [hne]
    · simp
  · rw [dif_neg hj]
    have hz : ∀ b : Fin k,b.val+1≠j.val := by intro b; omega
    simp [hz]

def masudaRowSign (m n : ℕ) (i : Fin (m+n)) : ℂ := if i.val<m then -1 else 1

def masudaShifted (m n : ℕ) (a z : ℂ) : Matrix (Fin (m+n)) (Fin (m+n)) ℂ :=
  Matrix.of fun i j=>if i.val<m then
    if j.val=0 then -(signedLaguerre (2*i.val+1:ℕ) (a+1)).eval (-z/2)
    else (signedLaguerre ((2*i.val+1:ℕ)-(j.val-1:ℕ):ℤ) a).eval (-z/2)
  else
    if j.val=0 then (signedLaguerre ((n:ℤ)-m-2*(i.val-m:ℕ)) (a+1)).eval (z/2)
    else (signedLaguerre ((n:ℤ)-m-2*(i.val-m:ℕ)+j.val) a).eval (z/2)

theorem signedLaguerre_pascal_eval (k : ℤ) (a z : ℂ) :
    (signedLaguerre k a).eval z =
      (signedLaguerre k (a+1)).eval z-(signedLaguerre (k-1) (a+1)).eval z := by
  have h:=congrArg (fun p : ℂ[X]=>p.eval z) (signedLaguerre_pascal k a)
  rw [Polynomial.eval_add] at h
  linear_combination h

/-- Exact column-difference conversion used in Lemma 4.5, equation (B.4). -/
theorem masudaShifted_matrix (m n : ℕ) (a z : ℂ) :
    masudaShifted m n a z =
      diagonal (masudaRowSign m n)*(masudaMatrix m n (a+1) z*backwardDifference (m+n)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.diagonal_mul,backwardDifference_apply]
  simp only [masudaShifted,masudaRowSign,masudaMatrix,Matrix.of_apply]
  by_cases hi : i.val<m
  · simp only [hi,ite_true]
    by_cases hj : j.val=0
    · simp [hj]
    · have hjp : 0<j.val := by omega
      rw [if_neg hj,dif_pos hjp]
      have he : ((2*i.val+1:ℕ):ℤ)-(j.val:ℤ) =
          ((2*i.val+1:ℕ):ℤ)-(j.val-1:ℕ)-1 := by omega
      rw [he]
      have h := signedLaguerre_pascal_eval (((2*i.val+1:ℕ):ℤ)-(j.val-1:ℕ)) a (-z/2)
      -- use the exact signed-index Pascal identity; no degree boundary guard.
      linear_combination h
  · simp only [hi,ite_false,one_mul]
    by_cases hj : j.val=0
    · simp [hj]
    · have hjp : 0<j.val := by omega
      rw [if_neg hj,dif_pos hjp]
      have he : ((n:ℤ)-m-2*(i.val-m:ℕ)+(j.val-1:ℕ)) =
          ((n:ℤ)-m-2*(i.val-m:ℕ)+j.val)-1 := by omega
      rw [he]
      exact signedLaguerre_pascal_eval ((n:ℤ)-m-2*(i.val-m:ℕ)+j.val) a (z/2)

theorem masudaRowSign_det (m n : ℕ) :
    (diagonal (masudaRowSign m n)).det=(-1:ℂ)^m := by
  rw [Matrix.det_diagonal,Fin.prod_univ_add]
  simp [masudaRowSign,Fin.val_castAdd,Fin.val_natAdd,
    Nat.not_lt.mpr (Nat.le_add_right m _)]

theorem masudaShifted_det (m n : ℕ) (a z : ℂ) :
    (masudaShifted m n a z).det=(-1:ℂ)^m*(masudaMatrix m n (a+1) z).det := by
  rw [masudaShifted_matrix,Matrix.det_mul,Matrix.det_mul,backwardDifference_det,mul_one,masudaRowSign_det]

def masudaRowPermutation (m n : ℕ) : Fin (n+m)≃Fin (m+n) :=
  (finSumFinEquiv : Fin n⊕Fin m≃Fin (n+m)).symm.trans
    ((Equiv.sumComm (Fin n) (Fin m)).trans
      ((Equiv.sumCongr (Fin.revPerm (n:=m)) (Equiv.refl (Fin n))).trans
        (finSumFinEquiv : Fin m⊕Fin n≃Fin (m+n))))

theorem masuda_universal_matrix (m n : ℕ) (a z : ℂ) :
    masudaMatrix n m a z =
      ((Polynomial.evalRingHom z).mapMatrix (universalCharacter m n a)).transpose.submatrix
         (masudaRowPermutation m n) (finCongr (Nat.add_comm n m)) := by
  apply Matrix.ext
  intro i j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv : Fin n⊕Fin m≃Fin (n+m)).surjective i
  rcases i with i|i
  · simp [masudaMatrix,masudaRowPermutation,universalCharacter,signedScaled,i.isLt,
      Nat.not_lt.mpr (Nat.le_add_right m i.val),Matrix.submatrix,Matrix.transpose_apply]
    congr 1
    ring
  · simp [masudaMatrix,masudaRowPermutation,universalCharacter,signedScaled,
      Nat.not_lt.mpr (Nat.le_add_right n i.val),Matrix.submatrix,Matrix.transpose_apply,
      Fin.revPerm_apply,Fin.val_rev]
    have hi : i.val<m := i.isLt
    have hj : j.val<n+m := j.isLt
    simp [show 0<m by omega]
    have hd : ((m:ℤ)-n-2*i.val+j.val) =
        2*((m-(i.val+1):ℕ):ℤ)+1-((m+n-1-j.val:ℕ):ℤ) := by omega
    rw [hd]
    congr 1
    · ring
    · congr 1
      rw [Nat.cast_sub (by omega : i.val+1≤m)]
      push_cast
      ring

def masudaUniversalSign (m n : ℕ) : ℂ :=
  ((Equiv.Perm.sign ((finCongr (Nat.add_comm n m)).symm.trans (masudaRowPermutation m n)) : ℤˣ) : ℤ)

theorem masuda_universal_det (m n : ℕ) (a z : ℂ) :
    (masudaMatrix n m a z).det = masudaUniversalSign m n *
      (universalCharacter m n a).det.eval z := by
  rw [masuda_universal_matrix]
  have h := Matrix.det_reindex (R:=ℂ) (masudaRowPermutation m n).symm
    (finCongr (Nat.add_comm n m)).symm
    ((Polynomial.evalRingHom z).mapMatrix (universalCharacter m n a)).transpose
  simpa only [Matrix.reindex_apply,Equiv.symm_symm,masudaUniversalSign,Matrix.det_transpose,
    ←RingHom.map_det,Polynomial.coe_evalRingHom] using h

end
end LaguerreDiscriminant
