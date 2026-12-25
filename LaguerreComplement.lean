module
public import LaguerreToeplitz
@[expose] public section
namespace LaguerreDiscriminant
open Matrix Finset
noncomputable section
variable {R : Type*} [CommRing R]

def splitKN (k n : ℕ) : Fin k ⊕ Fin n ≃ Fin (k+n) := finSumFinEquiv

def splitNK (k n : ℕ) : Fin n ⊕ Fin k ≃ Fin (k+n) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm n k))

def swapKN (k n : ℕ) : Fin n ⊕ Fin k ≃ Fin (k+n) :=
  (Equiv.sumComm (Fin n) (Fin k)).trans (splitKN k n)

def splitSign (k n : ℕ) : ℤ :=
  ↑(Equiv.Perm.sign ((swapKN k n).trans (splitNK k n).symm))

theorem splitKN_inl (k n : ℕ) (i : Fin k) :
    splitKN k n (Sum.inl i)=Fin.castAdd n i := rfl

theorem splitKN_inr (k n : ℕ) (j : Fin n) :
    splitKN k n (Sum.inr j)=Fin.natAdd k j := rfl

theorem splitNK_inl (k n : ℕ) (i : Fin n) :
    (splitNK k n (Sum.inl i)).val=i.val := rfl

theorem splitNK_inr (k n : ℕ) (j : Fin k) :
    (splitNK k n (Sum.inr j)).val=n+j.val := rfl

theorem splitSign_ne_zero (k n : ℕ) : splitSign k n≠0 :=
  Units.ne_zero _

/-- The mixed determinant construction gives complementary off-diagonal
minors for inverse matrices; the sign is a fixed permutation sign. -/
theorem complement_offdiag {k n : ℕ}
    (A B : Matrix (Fin (k+n)) (Fin (k+n)) R) (hBA : B*A=1) (hB : B.det=1) :
    (B.submatrix (fun i : Fin k => splitNK k n (Sum.inr i))
       (fun j : Fin k => splitKN k n (Sum.inl j))).det =
    (splitSign k n:R) *
      (A.submatrix (fun i : Fin n => splitKN k n (Sum.inr i))
        (fun j : Fin n => splitNK k n (Sum.inl j))).det := by
  classical
  let E := splitKN k n
  let F := splitNK k n
  let G := swapKN k n
  let X : Matrix (Fin (k+n)) (Fin (k+n)) R := Matrix.of fun i j =>
    Sum.elim (fun l : Fin k => (1 : Matrix (Fin (k+n)) (Fin (k+n)) R) i (E (Sum.inl l)))
      (fun l : Fin n => A i (F (Sum.inl l))) (E.symm j)
  let Y := B*X
  have hX : X.submatrix E E =
      Matrix.fromBlocks (1 : Matrix (Fin k) (Fin k) R)
        (A.submatrix (fun i : Fin k => E (Sum.inl i)) (fun j : Fin n => F (Sum.inl j)))
        0 (A.submatrix (fun i : Fin n => E (Sum.inr i)) (fun j : Fin n => F (Sum.inl j))) := by
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> simp [X,Matrix.one_apply]
  have hY : Y.submatrix F G =
      Matrix.fromBlocks (1 : Matrix (Fin n) (Fin n) R)
        (B.submatrix (fun i : Fin n => F (Sum.inl i)) (fun j : Fin k => E (Sum.inl j)))
        0 (B.submatrix (fun i : Fin k => F (Sum.inr i)) (fun j : Fin k => E (Sum.inl j))) := by
    have hYI (i : Fin (k+n)) (l : Fin k) : Y i (E (Sum.inl l))=B i (E (Sum.inl l)) := by
      simp only [Y,Matrix.mul_apply,X,Matrix.of_apply,Equiv.symm_apply_apply,Sum.elim_inl]
      rw [←Matrix.mul_apply,Matrix.mul_one]
    have hYA (i : Fin (k+n)) (l : Fin n) : Y i (E (Sum.inr l))=
        (1 : Matrix (Fin (k+n)) (Fin (k+n)) R) i (F (Sum.inl l)) := by
      simp only [Y,Matrix.mul_apply,X,Matrix.of_apply,Equiv.symm_apply_apply,Sum.elim_inr]
      rw [←Matrix.mul_apply,hBA]
    have hG₁ (l : Fin n) : G (Sum.inl l)=E (Sum.inr l) := rfl
    have hG₂ (l : Fin k) : G (Sum.inr l)=E (Sum.inl l) := rfl
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;> simp [hG₁,hG₂,hYI,hYA,Matrix.one_apply]
  have hdX := congrArg Matrix.det hX
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul] at hdX
  have hdY := congrArg Matrix.det hY
  rw [Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul] at hdY
  let p : Equiv.Perm (Fin n ⊕ Fin k) := G.trans F.symm
  have hperm : Y.submatrix F G=(Y.submatrix F F).submatrix id p := by
    apply Matrix.ext
    intro i j
    simp [p]
  rw [hperm,Matrix.det_permute',Matrix.det_submatrix_equiv_self] at hdY
  dsimp [Y] at hdY
  rw [Matrix.det_mul,hB,one_mul,hdX] at hdY
  exact hdY.symm

end
end LaguerreDiscriminant
