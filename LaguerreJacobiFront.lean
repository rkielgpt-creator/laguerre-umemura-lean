module
public import LaguerreJacobiBorder
public import Mathlib.GroupTheory.Perm.Fin
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

def frontHead {k : ℕ} (i : Fin 2) : Fin (k+2) := ⟨i.val,by have:=i.isLt;omega⟩

def frontTail {k : ℕ} (i : Fin k) : Fin (k+2) := i.succ.succ

def frontKeep {k : ℕ} (i : Fin 2) : Fin (k+1)→Fin (k+2) :=
  Fin.cases (frontHead i) frontTail

def frontEquiv (k : ℕ) : Fin k⊕Fin 2 ≃ Fin (k+2) :=
  (Equiv.sumComm (Fin k) (Fin 2)).trans
    ((finSumFinEquiv : Fin 2⊕Fin k≃Fin (2+k)).trans (finCongr (Nat.add_comm 2 k)))

theorem frontEquiv_inl (k : ℕ) (i : Fin k) :
    frontEquiv k (Sum.inl i)=frontTail i := by ext; simp [frontEquiv,frontTail]

theorem frontEquiv_inr (k : ℕ) (i : Fin 2) :
    frontEquiv k (Sum.inr i)=frontHead i := by ext; simp [frontEquiv,frontHead]

def singleFrontEquiv (k : ℕ) : Fin k⊕Fin 1 ≃ Fin (k+1) :=
  (Equiv.sumComm (Fin k) (Fin 1)).trans
    ((finSumFinEquiv : Fin 1⊕Fin k≃Fin (1+k)).trans (finCongr (Nat.add_comm 1 k)))

theorem singleFrontEquiv_inl (k : ℕ) (i : Fin k) :
    singleFrontEquiv k (Sum.inl i)=i.succ := by ext; simp [singleFrontEquiv]

theorem singleFrontEquiv_inr (k : ℕ) (i : Fin 1) :
    singleFrontEquiv k (Sum.inr i)=0 := by
  have hi : i=0 := Subsingleton.elim _ _
  subst i
  ext; simp [singleFrontEquiv]

/-- Jacobi identity for retaining either of the first two rows/columns, in
their existing order, and all of the remaining central block. -/
theorem jacobiFront {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (M : Matrix (Fin (k+2)) (Fin (k+2)) K) :
    M.det*(M.submatrix frontTail frontTail).det =
      (M.submatrix (frontKeep 0) (frontKeep 0)).det*(M.submatrix (frontKeep 1) (frontKeep 1)).det -
      (M.submatrix (frontKeep 0) (frontKeep 1)).det*(M.submatrix (frontKeep 1) (frontKeep 0)).det := by
  let A := M.submatrix frontTail frontTail
  let B := M.submatrix frontTail frontHead
  let C := M.submatrix frontHead frontTail
  let D := M.submatrix frontHead frontHead
  have hf : Matrix.fromBlocks A B C D = M.submatrix (frontEquiv k) (frontEquiv k) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [A,B,C,D,frontEquiv_inl,frontEquiv_inr]
  have hm (i j : Fin 2) :
      borderMinor A B C D i j =
        (M.submatrix (frontKeep i) (frontKeep j)).submatrix (singleFrontEquiv k) (singleFrontEquiv k) := by
    ext r c
    rcases r with r|r <;> rcases c with c|c <;>
      simp [borderMinor,A,B,C,D,singleFrontEquiv_inl,singleFrontEquiv_inr,frontKeep]
  have h := jacobiBorder A B C D
  rw [hf,hm,hm,hm,hm] at h
  simp only [Matrix.det_submatrix_equiv_self,A] at h
  exact h

theorem det_submatrix_sign {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (M : Matrix (Fin k) (Fin k) K) (σ τ : Equiv.Perm (Fin k)) :
    (M.submatrix σ τ).det =
      ((σ.sign:ℤˣ):ℤ)*((τ.sign:ℤˣ):ℤ)*M.det := by
  have he : (M.submatrix σ τ)=(M.submatrix σ id).submatrix id τ := by
    rw [Matrix.submatrix_submatrix]
    rfl
  rw [he,Matrix.det_permute',Matrix.det_permute]
  push_cast
  ring

def twoFront {k : ℕ} (p : Fin (k+2)) (q : Fin (k+1)) :
    Equiv.Perm (Fin (k+2)) := Equiv.Perm.decomposeFin'Symm p q.cycleRange.symm

theorem twoFront_sign {k : ℕ} (p : Fin (k+2)) (q : Fin (k+1)) :
    (twoFront p q).sign=(-1:ℤˣ)^(p.val+q.val) := by
  rw [twoFront,Equiv.Perm.sign_decomposeFin'Symm]
  change (-1:ℤˣ)^p.val * (q.cycleRange⁻¹).sign = _
  rw [Equiv.Perm.sign_inv,Fin.sign_cycleRange,pow_add]

theorem cycleSymm_sign {k : ℕ} (p : Fin (k+1)) :
    Equiv.Perm.sign p.cycleRange.symm=(-1:ℤˣ)^p.val := by
  change (p.cycleRange⁻¹).sign=_
  rw [Equiv.Perm.sign_inv,Fin.sign_cycleRange]

theorem twoFront_tail {k : ℕ} (p : Fin (k+2)) (q : Fin (k+1)) (i : Fin k) :
    twoFront p q (frontTail i)=p.succAbove (q.succAbove i) := by simp [twoFront,frontTail]

def firstRemaining {k : ℕ} (p : Fin (k+2)) (q : Fin (k+1)) (h : p.val≤q.val) : Fin (k+1) :=
  ⟨p.val,by have:=q.isLt;omega⟩

theorem ordered_succAbove_comm {k : ℕ} (p : Fin (k+2)) (q : Fin (k+1))
    (h : p.val≤q.val) (i : Fin k) :
    (p.succAbove q).succAbove ((firstRemaining p q h).succAbove i) =
      p.succAbove (q.succAbove i) := by
  apply Fin.ext
  simp only [Fin.succAbove,Fin.lt_def,Fin.val_castSucc,firstRemaining]
  split_ifs <;> simp_all <;> omega

theorem twoFront_keep_zero {k : ℕ} (p : Fin (k+2)) (q : Fin (k+1))
    (h : p.val≤q.val) :
    (twoFront p q : Fin (k+2)→Fin (k+2)) ∘ frontKeep (0:Fin 2) =
      (p.succAbove q).succAbove ∘ (firstRemaining p q h).cycleRange.symm := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · have hlt : (firstRemaining p q h).castSucc < p.succAbove q := by
      rw [Fin.succAbove_of_le_castSucc _ _ h]
      change p.val<q.val+1
      omega
    simp only [Function.comp_apply,frontKeep,Fin.cases_zero,frontHead,Fin.val_zero,twoFront,
      Equiv.Perm.decomposeFin'Symm_zero,Fin.cycleRange_symm_zero]
    rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    rfl
  · simp [frontKeep,twoFront_tail,ordered_succAbove_comm p q h]

theorem twoFront_keep_one {k : ℕ} (p : Fin (k+2)) (q : Fin (k+1)) :
    (twoFront p q : Fin (k+2)→Fin (k+2)) ∘ frontKeep (1:Fin 2) =
      p.succAbove ∘ q.cycleRange.symm := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · change twoFront p q ((0:Fin (k+1)).succ) = p.succAbove _
    rw [twoFront,Equiv.Perm.decomposeFin'Symm_succ,Fin.cycleRange_symm_zero]
  · simp [frontKeep,twoFront_tail]

theorem det_twoFront {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (M : Matrix (Fin (k+2)) (Fin (k+2)) K)
    (p c : Fin (k+2)) (q d : Fin (k+1)) :
    (M.submatrix (twoFront p q) (twoFront c d)).det =
      (-1:K)^(p.val+q.val+c.val+d.val)*M.det := by
  rw [det_submatrix_sign,twoFront_sign,twoFront_sign]
  simp only [pow_add,Units.val_mul,Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one]
  ring

theorem det_cycleFront {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (M : Matrix (Fin (k+1)) (Fin (k+1)) K) (p c : Fin (k+1)) :
    (M.submatrix p.cycleRange.symm c.cycleRange.symm).det =
      (-1:K)^(p.val+c.val)*M.det := by
  rw [det_submatrix_sign,cycleSymm_sign,cycleSymm_sign]
  simp [pow_add]

/-- Ordered two-row, two-column Desnanot-Jacobi with actual Fin.succAbove
minor maps. This includes every singular central block. -/
theorem jacobiOrdered {K : Type*} [Field K] [CharZero K] {k : ℕ}
    (M : Matrix (Fin (k+2)) (Fin (k+2)) K)
    (p c : Fin (k+2)) (q d : Fin (k+1))
    (hp : p.val≤q.val) (hc : c.val≤d.val) :
    M.det*(M.submatrix (p.succAbove∘q.succAbove) (c.succAbove∘d.succAbove)).det =
      (M.submatrix p.succAbove c.succAbove).det*
      (M.submatrix (p.succAbove q).succAbove (c.succAbove d).succAbove).det -
      (M.submatrix p.succAbove (c.succAbove d).succAbove).det*
      (M.submatrix (p.succAbove q).succAbove c.succAbove).det := by
  let N := M.submatrix (twoFront p q) (twoFront c d)
  have h := jacobiFront N
  have htail : N.submatrix frontTail frontTail =
      M.submatrix (p.succAbove∘q.succAbove) (c.succAbove∘d.succAbove) := by
    unfold N
    rw [Matrix.submatrix_submatrix]
    ext i j
    simp [twoFront_tail]
  have h00 : N.submatrix (frontKeep 0) (frontKeep 0) =
      (M.submatrix (p.succAbove q).succAbove (c.succAbove d).succAbove).submatrix
        (firstRemaining p q hp).cycleRange.symm (firstRemaining c d hc).cycleRange.symm := by
    unfold N
    rw [Matrix.submatrix_submatrix,Matrix.submatrix_submatrix,twoFront_keep_zero p q hp,twoFront_keep_zero c d hc]
  have h11 : N.submatrix (frontKeep 1) (frontKeep 1) =
      (M.submatrix p.succAbove c.succAbove).submatrix q.cycleRange.symm d.cycleRange.symm := by
    unfold N
    rw [Matrix.submatrix_submatrix,Matrix.submatrix_submatrix,twoFront_keep_one,twoFront_keep_one]
  have h01 : N.submatrix (frontKeep 0) (frontKeep 1) =
      (M.submatrix (p.succAbove q).succAbove c.succAbove).submatrix
        (firstRemaining p q hp).cycleRange.symm d.cycleRange.symm := by
    unfold N
    rw [Matrix.submatrix_submatrix,Matrix.submatrix_submatrix,twoFront_keep_zero p q hp,twoFront_keep_one]
  have h10 : N.submatrix (frontKeep 1) (frontKeep 0) =
      (M.submatrix p.succAbove (c.succAbove d).succAbove).submatrix
        q.cycleRange.symm (firstRemaining c d hc).cycleRange.symm := by
    unfold N
    rw [Matrix.submatrix_submatrix,Matrix.submatrix_submatrix,twoFront_keep_one,twoFront_keep_zero c d hc]
  rw [htail,h00,h11,h01,h10,det_cycleFront,det_cycleFront,det_cycleFront,det_cycleFront] at h
  simp only [N,det_twoFront,firstRemaining,pow_add] at h
  apply mul_left_cancel₀ (show (-1:K)^p.val*(-1:K)^q.val*(-1:K)^c.val*(-1:K)^d.val≠0 by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  linear_combination h


end
end LaguerreDiscriminant
