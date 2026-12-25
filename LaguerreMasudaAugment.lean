module
public import LaguerreMasudaColumns
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

def masudaAugmented (m n : ℕ) (a z : ℂ) :
    Matrix (Fin (m+n+1)) (Fin (m+n+1)) ℂ :=
  Matrix.of fun i j=>if i.val<m then
    (signedLaguerre ((2*i.val+1:ℕ)-(j.val:ℕ):ℤ) a).eval (-z/2)
  else (signedLaguerre ((n:ℤ)-m-2*(i.val-m:ℕ)+j.val) a).eval (z/2)

/-- The augmentation (B.3) of the Masuda determinant. The last row has
only its final unit entry, including the empty cases. -/
theorem masudaAugmented_det (m n : ℕ) (a z : ℂ) :
    (masudaAugmented m n a z).det=(masudaMatrix m n a z).det := by
  let B : Matrix (Fin (m+n)) (Fin 1) ℂ :=
    Matrix.of fun i _=>masudaAugmented m n a z i.castSucc (Fin.last (m+n))
  have hm : (masudaAugmented m n a z).submatrix
      (finSumFinEquiv : Fin (m+n)⊕Fin 1≃Fin (m+n+1))
      (finSumFinEquiv : Fin (m+n)⊕Fin 1≃Fin (m+n+1)) =
      Matrix.fromBlocks (masudaMatrix m n a z) B 0 1 := by
    apply Matrix.ext
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · simp [masudaAugmented,masudaMatrix]
    · have h : j=0 := Subsingleton.elim _ _
      subst j
      rfl
    · have h : i=0 := Subsingleton.elim _ _
      subst i
      simp only [Matrix.submatrix_apply,finSumFinEquiv_apply_right,finSumFinEquiv_apply_left,
        Fin.val_natAdd,Fin.val_zero,Fin.val_castAdd,add_zero,masudaAugmented,Matrix.of_apply,
        Matrix.fromBlocks_apply₂₁,Matrix.zero_apply]
      rw [if_neg (by omega)]
      have hk : (n:ℤ)-m-2*(m+n-m:ℕ)+j.val < 0 := by have := j.isLt; omega
      rw [signedLaguerre_neg a hk,Polynomial.eval_zero]
    · have hi : i=0 := Subsingleton.elim _ _
      have hj : j=0 := Subsingleton.elim _ _
      subst i
      subst j
      simp only [Matrix.submatrix_apply,finSumFinEquiv_apply_right,
        Fin.val_natAdd,Fin.val_zero,add_zero,masudaAugmented,Matrix.of_apply,Matrix.fromBlocks_apply₂₂,
        Matrix.one_apply,if_pos rfl]
      rw [if_neg (by omega)]
      have hk : (n:ℤ)-m-2*(m+n-m:ℕ)+(m+n:ℕ)=0 := by omega
      rw [hk]
      simp [signedLaguerre,laguerre]
  have h := congrArg Matrix.det hm
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one] at h
  exact h

end
end LaguerreDiscriminant
