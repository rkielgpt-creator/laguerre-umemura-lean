module
public import LaguerreMasudaBoundaryDiscrete
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

def boundaryD1 (m : ℕ) (a z : ℂ) : Matrix (Fin (m+2)) (Fin (m+2)) ℂ :=
  masudaShifted (m+1) 1 a z

theorem boundaryD1_bottom_last (m : ℕ) (a z : ℂ) :
    ((boundaryD1 m a z).submatrix (Fin.last (m+1)).succAbove
       (Fin.last (m+1)).succAbove).det=(-1:ℂ)^(m+1)*(masudaMatrix (m+1) 0 (a+1) z).det := by
  have h : (boundaryD1 m a z).submatrix (Fin.last (m+1)).succAbove
       (Fin.last (m+1)).succAbove=masudaShifted (m+1) 0 a z := by
    ext i j
    have hi:=i.isLt
    simp [boundaryD1,masudaShifted,Fin.succAbove_last,show i.val≤m by omega]
  rw [h,masudaShifted_det]

theorem boundaryD1_top_first (m : ℕ) (a z : ℂ) :
    ((boundaryD1 m a z).submatrix (boundaryTop m).succAbove
       (0:Fin (m+2)).succAbove).det = (masudaMatrix m 1 a z).det := by
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply,boundaryD1,masudaShifted,masudaMatrix,Matrix.of_apply,
    succAbove_val_general,boundaryTop,Fin.val_zero,not_lt_zero,ite_false]
  split_ifs <;> simp_all
  all_goals first | omega | (congr 1 <;> congr 1 <;> ring)

theorem boundaryD1_bottom_first (m : ℕ) (a z : ℂ) :
    ((boundaryD1 m a z).submatrix (Fin.last (m+1)).succAbove
       (0:Fin (m+2)).succAbove).det=(masudaMatrix (m+1) 0 a z).det := by
  congr 1
  ext i j
  have hi:=i.isLt
  simp [boundaryD1,masudaShifted,masudaMatrix,Fin.succAbove_last,succAbove_val_general,show i.val≤m by omega]

theorem boundaryD1_center (m : ℕ) (a z : ℂ) :
    ((boundaryD1 m a z).submatrix
      ((boundaryTop m).succAbove ∘ (Fin.last m).succAbove)
      ((0:Fin (m+2)).succAbove ∘ (Fin.last m).succAbove)).det =
        (masudaMatrix m 0 a z).det := by
  congr 1
  ext i j
  have hi:=i.isLt
  simp [boundaryD1,masudaShifted,masudaMatrix,Fin.succAbove_last,succAbove_val_general,boundaryTop,hi]

theorem masudaShiftedAugmented_det_all (m n : ℕ) (a z : ℂ) :
    (masudaShiftedAugmented m n a z).det=(masudaShifted m n a z).det := by
  by_cases hk : 0<m+n
  · exact masudaShiftedAugmented_det m n a z hk
  · have hm : m=0 := by omega
    have hn : n=0 := by omega
    subst m; subst n
    simp [masudaShiftedAugmented,Matrix.det_fin_one,Matrix.det_fin_zero,signedLaguerre,laguerre]

theorem boundaryD1_top_last (m : ℕ) (a z : ℂ) :
    ((boundaryD1 m a z).submatrix (boundaryTop m).succAbove
       (Fin.last (m+1)).succAbove).det =
      (-1:ℂ)^m*(masudaMatrix m 0 (a+1) z).det := by
  have he : (boundaryD1 m a z).submatrix (boundaryTop m).succAbove
      (Fin.last (m+1)).succAbove = masudaShiftedAugmented m 0 a z := by
    ext i j
    simp only [Matrix.submatrix_apply,boundaryD1,masudaShifted,masudaShiftedAugmented,
      Matrix.of_apply,Fin.succAbove_last,Fin.val_castSucc,succAbove_val_general,boundaryTop]
    split_ifs <;> simp_all
    all_goals first | omega | (congr 1 <;> congr 1 <;> ring)
  rw [he,masudaShiftedAugmented_det_all,masudaShifted_det]

theorem masuda_bilinear_416_pure_top (m : ℕ) (a z : ℂ) :
    (masudaMatrix (m+1) 1 (a+1) z).det*(masudaMatrix m 0 a z).det =
      (masudaMatrix m 1 a z).det*(masudaMatrix (m+1) 0 (a+1) z).det +
      (masudaMatrix m 0 (a+1) z).det*(masudaMatrix (m+1) 0 a z).det := by
  let p:=boundaryTop m
  let q : Fin (m+1):=Fin.last m
  let c : Fin (m+2):=0
  let d : Fin (m+1):=Fin.last m
  have hp : p.val≤q.val := by rfl
  have hc : c.val≤d.val := by simp [c,d]
  have hs : p.succAbove q=Fin.last (m+1) := by
    apply Fin.ext
    simp [p,q,boundaryTop,succAbove_val_general]
  have hd : c.succAbove d=Fin.last (m+1) := by
    apply Fin.ext
    simp [c,d,succAbove_val_general]
  have h := jacobiOrdered (boundaryD1 m a z) p c q d hp hc
  rw [hs,hd] at h
  change (boundaryD1 m a z).det * ((boundaryD1 m a z).submatrix
      ((boundaryTop m).succAbove ∘ (Fin.last m).succAbove)
      ((0:Fin (m+2)).succAbove ∘ (Fin.last m).succAbove)).det =
      ((boundaryD1 m a z).submatrix (boundaryTop m).succAbove (0:Fin (m+2)).succAbove).det *
      ((boundaryD1 m a z).submatrix (Fin.last (m+1)).succAbove (Fin.last (m+1)).succAbove).det -
      ((boundaryD1 m a z).submatrix (boundaryTop m).succAbove (Fin.last (m+1)).succAbove).det *
      ((boundaryD1 m a z).submatrix (Fin.last (m+1)).succAbove (0:Fin (m+2)).succAbove).det at h
  rw [boundaryD1_center,boundaryD1_top_first,boundaryD1_bottom_last,boundaryD1_top_last,boundaryD1_bottom_first,boundaryD1,masudaShifted_det] at h
  apply mul_left_cancel₀ (pow_ne_zero (m+1) (by norm_num : (-1:ℂ)≠0))
  simp only [pow_succ] at h ⊢
  linear_combination h

theorem masudaPolynomial_bilinear_416_pure_top (m : ℕ) (r : ℂ) :
    masudaPolynomial (m+1) 1 (r+1)*masudaPolynomial m 0 r =
      masudaPolynomial m 1 r*masudaPolynomial (m+1) 0 (r+1)+
      masudaPolynomial m 0 (r+1)*masudaPolynomial (m+1) 0 r := by
  apply Polynomial.funext
  intro z
  simp only [Polynomial.eval_mul,Polynomial.eval_add,masudaPolynomial_eval]
  have h:=masuda_bilinear_416_pure_top m (r-1) z
  rw [show r-1+1=r by ring] at h
  rw [show r+1-1=r by ring]
  exact h


theorem masudaPolynomial_bilinear_46_pure_top_first (m : ℕ) (r : ℂ) :
    (Polynomial.C (1/2:ℂ)*Polynomial.X)*masudaPolynomial (m+1) 0 (r+2)*
      masudaPolynomial m 0 (r-1) =
      -masudaPolynomial (m+1) 1 (r+1)*masudaPolynomial m 0 r+
      Polynomial.C (r+(m:ℂ)+2)*masudaPolynomial m 0 (r+1)*
        masudaPolynomial (m+1) 0 r := by
  have h1:=masudaPolynomial_bilinear_416_pure_top m r
  have h2:=masudaPolynomial_bilinear_417_pure_top m r
  have hC : Polynomial.C (r+(m:ℂ)+2)=Polynomial.C (r+(m:ℂ)+1)+1 := by
    rw [←Polynomial.C_1,←map_add]
    congr 1
    ring
  rw [hC]
  linear_combination h2+h1

end
end LaguerreDiscriminant
