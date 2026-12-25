module
public import LaguerreHermiteSeries
@[expose] public section
namespace LaguerreDiscriminant
open Matrix Finset
noncomputable section
variable {R : Type*} [CommRing R]

/-- Complementary minors in arbitrarily chosen row and column order, for
inverse matrices of unit determinant. -/
theorem complement_any {k n:ℕ} (A B:Matrix (Fin (k+n)) (Fin (k+n)) R)
    (hBA:B*A=1) (hB:B.det=1)
    (E:Fin k ⊕ Fin n ≃ Fin (k+n)) (F:Fin n ⊕ Fin k ≃ Fin (k+n)) :
    (B.submatrix (fun i:Fin k=>F (Sum.inr i)) (fun j:Fin k=>E (Sum.inl j))).det =
      (↑(Equiv.Perm.sign (((Equiv.sumComm (Fin n) (Fin k)).trans E).trans F.symm)):R)*
      (A.submatrix (fun i:Fin n=>E (Sum.inr i)) (fun j:Fin n=>F (Sum.inl j))).det := by
  classical
  let G := (Equiv.sumComm (Fin n) (Fin k)).trans E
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
  change _ = (↑(Equiv.Perm.sign (G.trans F.symm)):R)*_
  exact hdY.symm

end
end LaguerreDiscriminant
