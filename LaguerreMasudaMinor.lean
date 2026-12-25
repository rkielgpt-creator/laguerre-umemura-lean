module
public import LaguerreMasudaForward
public import LaguerreJacobiFront
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

def masudaShiftedAugmented (m n : ℕ) (a z : ℂ) :
    Matrix (Fin (m+n+1)) (Fin (m+n+1)) ℂ :=
  Matrix.of fun i j=>if i.val<m then
    if j.val=0 then -(signedLaguerre (2*i.val+1:ℕ) (a+1)).eval (-z/2)
    else (signedLaguerre ((2*i.val+1:ℕ)-(j.val-1:ℕ):ℤ) a).eval (-z/2)
  else
    if j.val=0 then (signedLaguerre ((n:ℤ)-m-2*(i.val-m:ℕ)) (a+1)).eval (z/2)
    else (signedLaguerre ((n:ℤ)-m-2*(i.val-m:ℕ)+j.val) a).eval (z/2)

theorem masudaShiftedAugmented_det (m n : ℕ) (a z : ℂ) (hk : 0<m+n) :
    (masudaShiftedAugmented m n a z).det=(masudaShifted m n a z).det := by
  let B : Matrix (Fin (m+n)) (Fin 1) ℂ :=
    Matrix.of fun i _=>masudaShiftedAugmented m n a z i.castSucc (Fin.last (m+n))
  have hm : (masudaShiftedAugmented m n a z).submatrix
      (finSumFinEquiv : Fin (m+n)⊕Fin 1≃Fin (m+n+1))
      (finSumFinEquiv : Fin (m+n)⊕Fin 1≃Fin (m+n+1)) =
      Matrix.fromBlocks (masudaShifted m n a z) B 0 1 := by
    apply Matrix.ext
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · have he : Fin.castAdd 1 j=0 ↔ j.val=0 := by
        constructor
        · intro h; simpa using congrArg Fin.val h
        · intro h; apply Fin.ext; simpa using h
      simp [masudaShiftedAugmented,masudaShifted,he]
    · have h : j=0 := Subsingleton.elim _ _
      subst j
      rfl
    · have h : i=0 := Subsingleton.elim _ _
      subst i
      simp only [Matrix.submatrix_apply,finSumFinEquiv_apply_right,finSumFinEquiv_apply_left,
        Fin.val_natAdd,Fin.val_zero,Fin.val_castAdd,add_zero,masudaShiftedAugmented,Matrix.of_apply,
        Matrix.fromBlocks_apply₂₁,Matrix.zero_apply]
      rw [if_neg (by omega)]
      split_ifs with hj
      · have hh : (n:ℤ)-m-2*(m+n-m:ℕ)<0 := by omega
        rw [signedLaguerre_neg _ hh,Polynomial.eval_zero]
      · have hh : (n:ℤ)-m-2*(m+n-m:ℕ)+j.val<0 := by have := j.isLt; omega
        rw [signedLaguerre_neg _ hh,Polynomial.eval_zero]
    · have hi : i=0 := Subsingleton.elim _ _
      have hj : j=0 := Subsingleton.elim _ _
      subst i
      subst j
      simp only [Matrix.submatrix_apply,finSumFinEquiv_apply_right,
        Fin.val_natAdd,Fin.val_zero,add_zero,masudaShiftedAugmented,Matrix.of_apply,
        Matrix.fromBlocks_apply₂₂,Matrix.one_apply]
      rw [if_neg (by omega),if_neg (by omega)]
      have hh : (n:ℤ)-m-2*(m+n-m:ℕ)+(m+n:ℕ)=0 := by omega
      rw [hh]
      simp [signedLaguerre,laguerre]
  have h := congrArg Matrix.det hm
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one] at h
  exact h

/-- The determinant D in (4.19), for original positive indices m+1,n+1.
An arithmetic cast gives the convenient square size m+n+3. -/
def lemmaD (m n : ℕ) (a z : ℂ) : Matrix (Fin (m+n+3)) (Fin (m+n+3)) ℂ :=
  Matrix.of fun i j=>if i.val<m+1 then
    if j.val=0 then -(signedLaguerre (2*i.val+1:ℕ) (a+1)).eval (-z/2)
    else (signedLaguerre ((2*i.val+1:ℕ)-(j.val-1:ℕ):ℤ) a).eval (-z/2)
  else
    if j.val=0 then (signedLaguerre ((n+1:ℤ)-m-2*(i.val-(m+1):ℕ)) (a+1)).eval (z/2)
    else (signedLaguerre ((n+1:ℤ)-m-2*(i.val-(m+1):ℕ)+j.val) a).eval (z/2)

theorem lemmaD_det (m n : ℕ) (a z : ℂ) :
    (lemmaD m n a z).det=(-1:ℂ)^(m+1)*(masudaMatrix (m+1) (n+2) (a+1) z).det := by
  have he : lemmaD m n a z =
      (masudaShifted (m+1) (n+2) a z).submatrix (finCongr (by omega : m+n+3=(m+1)+(n+2)))
        (finCongr (by omega : m+n+3=(m+1)+(n+2))) := by
    ext i j
    simp [lemmaD,masudaShifted]
    split_ifs <;> congr 3 <;> ring
  rw [he,Matrix.det_submatrix_equiv_self,masudaShifted_det]

def lemmaD_topRow (m n : ℕ) : Fin (m+n+3) := ⟨m,by omega⟩
def lemmaD_bottomRow (m n : ℕ) : Fin (m+n+3) := ⟨m+1,by omega⟩

theorem succAbove_val_general {k : ℕ} (p : Fin (k+1)) (i : Fin k) :
    (p.succAbove i).val=if i.val<p.val then i.val else i.val+1 := by
  by_cases h : i.val<p.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    simp [h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h)]
    simp [h]

theorem lemmaD_top_first (m n : ℕ) (a z : ℂ) :
    ((lemmaD m n a z).submatrix (lemmaD_topRow m n).succAbove
       (0:Fin (m+n+3)).succAbove).det = (masudaMatrix m (n+2) a z).det := by
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply,lemmaD,masudaMatrix,Matrix.of_apply,succAbove_val_general,
    lemmaD_topRow,Fin.val_mk,Fin.val_zero,not_lt_zero,ite_false]
  split_ifs <;> simp_all
  all_goals first | omega | (congr 1 <;> congr 1 <;> ring)

theorem lemmaD_bottom_first (m n : ℕ) (a z : ℂ) :
    ((lemmaD m n a z).submatrix (lemmaD_bottomRow m n).succAbove
       (0:Fin (m+n+3)).succAbove).det = (masudaMatrix (m+1) (n+1) a z).det := by
  have he : (lemmaD m n a z).submatrix (lemmaD_bottomRow m n).succAbove
      (0:Fin (m+n+3)).succAbove =
      (masudaMatrix (m+1) (n+1) a z).submatrix
        (finCongr (by omega : m+n+2=(m+1)+(n+1)))
        (finCongr (by omega : m+n+2=(m+1)+(n+1))) := by
    ext i j
    simp only [Matrix.submatrix_apply,lemmaD,masudaMatrix,Matrix.of_apply,succAbove_val_general,
      lemmaD_bottomRow,Fin.val_zero,not_lt_zero,ite_false,finCongr_apply,Fin.val_cast]
    split_ifs <;> simp_all
    all_goals first | omega | (congr 1 <;> congr 1 <;> ring)
  rw [he,Matrix.det_submatrix_equiv_self]

theorem lemmaD_top_last (m n : ℕ) (a z : ℂ) :
    ((lemmaD m n a z).submatrix (lemmaD_topRow m n).succAbove
       (Fin.last (m+n+2)).succAbove).det =
      (-1:ℂ)^m*(masudaMatrix m (n+1) (a+1) z).det := by
  have he : (lemmaD m n a z).submatrix (lemmaD_topRow m n).succAbove
      (Fin.last (m+n+2)).succAbove = masudaShiftedAugmented m (n+1) a z := by
    ext i j
    simp only [Matrix.submatrix_apply,lemmaD,masudaShiftedAugmented,Matrix.of_apply,
      Fin.succAbove_last,Fin.val_castSucc,succAbove_val_general,lemmaD_topRow,Fin.val_mk]
    split_ifs <;> simp_all
    all_goals first | omega | (congr 1 <;> congr 1 <;> ring)
  rw [he,masudaShiftedAugmented_det _ _ _ _ (by omega),masudaShifted_det]

theorem lemmaD_bottom_last (m n : ℕ) (a z : ℂ) :
    ((lemmaD m n a z).submatrix (lemmaD_bottomRow m n).succAbove
       (Fin.last (m+n+2)).succAbove).det =
      (-1:ℂ)^(m+1)*(masudaMatrix (m+1) n (a+1) z).det := by
  have he : (lemmaD m n a z).submatrix (lemmaD_bottomRow m n).succAbove
      (Fin.last (m+n+2)).succAbove =
      (masudaShiftedAugmented (m+1) n a z).submatrix
        (finCongr (by omega : m+n+2=(m+1)+n+1))
        (finCongr (by omega : m+n+2=(m+1)+n+1)) := by
    ext i j
    simp only [Matrix.submatrix_apply,lemmaD,masudaShiftedAugmented,Matrix.of_apply,
      Fin.succAbove_last,Fin.val_castSucc,succAbove_val_general,lemmaD_bottomRow,Fin.val_mk,
      finCongr_apply,Fin.val_cast]
    split_ifs <;> simp_all
    all_goals first | omega | (congr 1 <;> congr 1 <;> ring)
  rw [he,Matrix.det_submatrix_equiv_self,masudaShiftedAugmented_det _ _ _ _ (by omega),masudaShifted_det]

theorem lemmaD_center (m n : ℕ) (a z : ℂ) :
    ((lemmaD m n a z).submatrix
      ((lemmaD_topRow m n).succAbove ∘ (⟨m,by omega⟩ : Fin (m+n+2)).succAbove)
      ((0:Fin (m+n+3)).succAbove ∘ (Fin.last (m+n+1)).succAbove)).det =
        (masudaMatrix m n a z).det := by
  have he : (lemmaD m n a z).submatrix
      ((lemmaD_topRow m n).succAbove ∘ (⟨m,by omega⟩ : Fin (m+n+2)).succAbove)
      ((0:Fin (m+n+3)).succAbove ∘ (Fin.last (m+n+1)).succAbove) =
      masudaAugmented m n a z := by
    ext i j
    simp only [Matrix.submatrix_apply,Function.comp_apply,lemmaD,masudaAugmented,Matrix.of_apply,
      Fin.succAbove_last,Fin.val_castSucc,succAbove_val_general,lemmaD_topRow,Fin.val_mk,Fin.val_zero,
      not_lt_zero,ite_false]
    split_ifs <;> simp_all
    all_goals first | omega | (congr 1 <;> congr 1 <;> ring)
  rw [he,masudaAugmented_det]

/-- First exact universal-character bilinear identity (Masuda et al. (4.16)),
with both original indices positive, obtained from the literal determinant D
and its five exact minor identities. -/
theorem masuda_bilinear_416 (m n : ℕ) (a z : ℂ) :
    (masudaMatrix (m+1) (n+2) (a+1) z).det*(masudaMatrix m n a z).det =
      (masudaMatrix m (n+2) a z).det*(masudaMatrix (m+1) n (a+1) z).det +
      (masudaMatrix m (n+1) (a+1) z).det*(masudaMatrix (m+1) (n+1) a z).det := by
  let p:=lemmaD_topRow m n
  let q : Fin (m+n+2):=⟨m,by omega⟩
  let c : Fin (m+n+3):=0
  let d : Fin (m+n+2):=Fin.last (m+n+1)
  have hp : p.val≤q.val := by rfl
  have hc : c.val≤d.val := by simp [c,d]
  have hs : p.succAbove q=lemmaD_bottomRow m n := by
    apply Fin.ext
    simp [p,q,lemmaD_topRow,lemmaD_bottomRow,succAbove_val_general]
  have hd : c.succAbove d=Fin.last (m+n+2) := by
    apply Fin.ext
    simp [c,d,succAbove_val_general]
  have h := jacobiOrdered (lemmaD m n a z) p c q d hp hc
  rw [hs,hd] at h
  change (lemmaD m n a z).det * ((lemmaD m n a z).submatrix
      ((lemmaD_topRow m n).succAbove ∘ (⟨m,by omega⟩ : Fin (m+n+2)).succAbove)
      ((0:Fin (m+n+3)).succAbove ∘ (Fin.last (m+n+1)).succAbove)).det =
      ((lemmaD m n a z).submatrix (lemmaD_topRow m n).succAbove (0:Fin (m+n+3)).succAbove).det *
      ((lemmaD m n a z).submatrix (lemmaD_bottomRow m n).succAbove (Fin.last (m+n+2)).succAbove).det -
      ((lemmaD m n a z).submatrix (lemmaD_topRow m n).succAbove (Fin.last (m+n+2)).succAbove).det *
      ((lemmaD m n a z).submatrix (lemmaD_bottomRow m n).succAbove (0:Fin (m+n+3)).succAbove).det at h
  rw [lemmaD_det,lemmaD_center,lemmaD_top_first,lemmaD_bottom_last,lemmaD_top_last,lemmaD_bottom_first] at h
  apply mul_left_cancel₀ (pow_ne_zero (m+1) (by norm_num : (-1:ℂ)≠0))
  simp only [pow_succ] at h ⊢
  linear_combination h

end
end LaguerreDiscriminant
