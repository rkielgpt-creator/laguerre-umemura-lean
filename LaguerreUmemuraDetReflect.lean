module
public import LaguerreUmemuraReflection
public import Mathlib.Data.Fin.Rev
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

def rowIndex {m n : ℕ} (i : Fin m⊕Fin n) : ℕ :=
  (finSumFinEquiv i : Fin (m+n)).val

def universalBlock (m n : ℕ) (a z : ℂ) : Matrix (Fin m⊕Fin n) (Fin m⊕Fin n) ℂ :=
  Matrix.of fun i j=>Sum.elim
    (fun l : Fin m=>(signedLaguerre ((2*l.val+1:ℕ)-(m+n-1-rowIndex i:ℕ):ℤ) a).eval (z/2))
    (fun l : Fin n=>(signedLaguerre ((2*l.val+1:ℕ)-(rowIndex i:ℕ):ℤ) a).eval (-z/2)) j

theorem universalBlock_det (m n : ℕ) (a z : ℂ) :
    (universalBlock m n a z).det=(universalCharacter m n a).det.eval z := by
  rw [show (universalCharacter m n a).det.eval z =
      ((Polynomial.evalRingHom z).mapMatrix (universalCharacter m n a)).det from
      (Polynomial.evalRingHom z).map_det _]
  rw [←Matrix.det_submatrix_equiv_self (finSumFinEquiv : Fin m⊕Fin n≃Fin (m+n))]
  congr 1
  apply Matrix.ext
  intro i j
  rcases j with j|j
  · simp [universalBlock,universalCharacter,signedScaled,rowIndex,j.isLt]; congr 1; ring
  · simp [universalBlock,universalCharacter,signedScaled,rowIndex,Nat.not_lt.mpr (Nat.le_add_right m j.val)]; congr 1; ring

def evenColumnMix (k : ℕ) (a z : ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j=>if i.val≤j.val then PowerSeries.coeff (2*(j.val-i.val)) (paritySeries a z) else 0

theorem evenColumnMix_det (k : ℕ) (a z : ℂ) : (evenColumnMix k a z).det=1 := by
  have ht : (evenColumnMix k a z).IsUpperTriangular := by
    intro i j h
    have hh : j.val < i.val := h
    simp [evenColumnMix,show ¬i≤j from not_le.mpr h]
  rw [Matrix.det_of_isUpperTriangular ht]
  apply Finset.prod_eq_one
  intro i _
  simp [evenColumnMix,PowerSeries.coeff_zero_eq_constantCoeff,paritySeries_constant]

theorem mixSum {k : ℕ} (j : Fin k) (p b : ℕ→ℂ) :
    (∑ i : Fin k,p i.val*(if i.val≤j.val then b (j.val-i.val) else 0)) =
      ∑ l ∈ range (j.val+1),b l*p (j.val-l) := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=>p i*(if i≤j.val then b (j.val-i) else 0))]
  have hsub : (∑ i∈range (j.val+1),p i*(if i≤j.val then b (j.val-i) else 0)) =
      ∑ i∈range k,p i*(if i≤j.val then b (j.val-i) else 0) := by
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i hi hn
    have h : ¬i≤j.val := by simp [Finset.mem_range] at hn; omega
    simp [h]
  rw [←hsub]
  have hc : (∑ i∈range (j.val+1),p i*(if i≤j.val then b (j.val-i) else 0)) =
      ∑ i∈range (j.val+1),p i*b (j.val-i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [if_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]
  rw [hc,←Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i≤j.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [show j.val+1-1-i=j.val-i by omega,show j.val-(j.val-i)=i by omega,mul_comm]

def universalMix (m n : ℕ) (a z : ℂ) : Matrix (Fin m⊕Fin n) (Fin m⊕Fin n) ℂ :=
  Matrix.fromBlocks (evenColumnMix m a (z/2)) 0 0 (evenColumnMix n a (-z/2))

theorem universalMix_det (m n : ℕ) (a z : ℂ) : (universalMix m n a z).det=1 := by
  rw [universalMix,Matrix.det_fromBlocks_zero₂₁,evenColumnMix_det,evenColumnMix_det,mul_one]

def universalSwapRow (m n : ℕ) : Fin m⊕Fin n ≃ Fin n⊕Fin m :=
  (finSumFinEquiv : Fin m⊕Fin n≃Fin (m+n)).trans
    ((Fin.revPerm (n:=m+n)).trans
      ((finCongr (Nat.add_comm m n)).trans (finSumFinEquiv : Fin n⊕Fin m≃Fin (n+m)).symm))

theorem universalSwapRow_index (m n : ℕ) (i : Fin m⊕Fin n) :
    rowIndex (universalSwapRow m n i)=m+n-1-rowIndex i := by
  simp [rowIndex,universalSwapRow,Fin.revPerm_apply,Fin.val_rev]; omega

theorem rowIndex_lt {m n : ℕ} (i : Fin m⊕Fin n) : rowIndex i < m+n :=
  (finSumFinEquiv i : Fin (m+n)).isLt

def universalRowSign {m n : ℕ} (i : Fin m⊕Fin n) : ℂ := (-1:ℂ)^(rowIndex i+1)

def universalColSign {m n : ℕ} (j : Fin m⊕Fin n) : ℂ :=
  Sum.elim (fun _ : Fin m=>(-1:ℂ)^(m+n-1)) (fun _ : Fin n=>1) j

theorem universalSign_left {m n : ℕ} (i : Fin m⊕Fin n) (j : Fin m) :
    universalRowSign i * universalColSign (n:=n) (Sum.inl j) =
       (-1:ℂ)^(m+n-1-rowIndex i+1) := by
  unfold universalRowSign universalColSign
  simp only [Sum.elim_inl]
  rw [←pow_add]
  have hi := rowIndex_lt i
  have h : rowIndex i+1+(m+n-1)=(m+n-1-rowIndex i+1)+2*rowIndex i := by omega
  rw [h,pow_add,pow_mul]
  norm_num

theorem universalMix_action_left (m n : ℕ) (a z : ℂ) (i : Fin m⊕Fin n) (j : Fin m) :
    (universalBlock m n a z*universalMix m n a z) i (Sum.inl j) =
      ∑ l∈range (j.val+1),PowerSeries.coeff (2*l) (paritySeries a (z/2)) *
        (signedLaguerre ((2*(j.val-l)+1:ℕ)-(m+n-1-rowIndex i:ℕ):ℤ) a).eval (z/2) := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp [universalMix,universalBlock,evenColumnMix]
  simpa [mul_ite] using mixSum j (fun l=>(signedLaguerre ((2*l+1:ℕ)-(m+n-1-rowIndex i:ℕ):ℤ) a).eval (z/2))
    (fun l=>PowerSeries.coeff (2*l) (paritySeries a (z/2)))

theorem universalMix_action_right (m n : ℕ) (a z : ℂ) (i : Fin m⊕Fin n) (j : Fin n) :
    (universalBlock m n a z*universalMix m n a z) i (Sum.inr j) =
      ∑ l∈range (j.val+1),PowerSeries.coeff (2*l) (paritySeries a (-z/2)) *
        (signedLaguerre ((2*(j.val-l)+1:ℕ)-(rowIndex i:ℕ):ℤ) a).eval (-z/2) := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp [universalMix,universalBlock,evenColumnMix]
  simpa [mul_ite] using mixSum j (fun l=>(signedLaguerre ((2*l+1:ℕ)-(rowIndex i:ℕ):ℤ) a).eval (-z/2))
    (fun l=>PowerSeries.coeff (2*l) (paritySeries a (-z/2)))

theorem universalBlock_reflect_matrix (m n : ℕ) (a z : ℂ) :
    (universalBlock n m (-a-2) z).submatrix (universalSwapRow m n) (Equiv.sumComm (Fin m) (Fin n)) =
      diagonal (universalRowSign (m:=m) (n:=n)) *
      (universalBlock m n a z*universalMix m n a z) *
      diagonal (universalColSign (m:=m) (n:=n)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  rcases j with j|j
  · rw [universalMix_action_left, mul_right_comm,universalSign_left]
    have h:=signedLaguerreReflect a (z/2) j.val (m+n-1-rowIndex i)
    simpa [Matrix.submatrix,universalBlock,universalSwapRow_index,Nat.add_comm n m,neg_div] using h
  · rw [universalMix_action_right]
    simp only [universalColSign,Sum.elim_inr,mul_one,universalRowSign]
    have h := signedLaguerreReflect a (-z/2) j.val (rowIndex i)
    have hi:=rowIndex_lt i
    have he : n+m-1-(m+n-1-rowIndex i)=rowIndex i := by omega
    simpa [Matrix.submatrix,universalBlock,universalSwapRow_index,he,neg_div] using h

def blockReflectSign (m n : ℕ) : ℂ :=
  ((Equiv.Perm.sign ((Equiv.sumComm (Fin m) (Fin n)).symm.trans (universalSwapRow m n)) : ℤˣ) : ℤ)

def blockReflectFactor (m n : ℕ) : ℂ :=
  ((∏ i : Fin m⊕Fin n,universalRowSign i) * (∏ j : Fin m⊕Fin n,universalColSign j)) /
    blockReflectSign m n

theorem blockReflectSign_ne (m n : ℕ) : blockReflectSign m n ≠ 0 := by
  unfold blockReflectSign
  exact_mod_cast Units.ne_zero _

theorem universalCharacter_reflect_det (m n : ℕ) (a z : ℂ) :
    (universalCharacter n m (-a-2)).det.eval z =
      blockReflectFactor m n * (universalCharacter m n a).det.eval z := by
  have h := congrArg Matrix.det (universalBlock_reflect_matrix m n a z)
  have hs : ((universalBlock n m (-a-2) z).submatrix (universalSwapRow m n)
      (Equiv.sumComm (Fin m) (Fin n))).det =
      blockReflectSign m n * (universalBlock n m (-a-2) z).det := by
    simpa only [Matrix.reindex_apply,Equiv.symm_symm,blockReflectSign] using
      Matrix.det_reindex (R:=ℂ) (universalSwapRow m n).symm
        (Equiv.sumComm (Fin m) (Fin n)).symm (universalBlock n m (-a-2) z)
  rw [hs,Matrix.det_mul,Matrix.det_mul,Matrix.det_mul,universalMix_det,mul_one,
    Matrix.det_diagonal,Matrix.det_diagonal,universalBlock_det,universalBlock_det] at h
  apply mul_left_cancel₀ (blockReflectSign_ne m n)
  rw [h]
  unfold blockReflectFactor
  field_simp [blockReflectSign_ne m n]

def umemuraUniversalFactor (m n : ℕ) : ℂ :=
  umemuraNormalization m n * (∏ j,universalColumnFactor m n j) / (universalRowMatrix (m+n)).det

theorem umemuraUniversalFactor_ne (m n : ℕ) : umemuraUniversalFactor m n≠0 := by
  unfold umemuraUniversalFactor
  apply div_ne_zero _ (universalRowMatrix_ne_zero _)
  apply mul_ne_zero (umemuraNormalization_ne_zero _ _)
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  unfold universalColumnFactor
  split_ifs <;> exact pow_ne_zero _ (by norm_num)

theorem umemura_eq_universal (m n : ℕ) (a : ℂ) :
    umemura m n a = Polynomial.C (umemuraUniversalFactor m n) *
      (universalCharacter m n (a+(m+n-1:ℕ))).det := by
  have h := universalCharacter_det_equiv m n a
  apply mul_left_cancel₀ (show Polynomial.C (universalRowMatrix (m+n)).det ≠ 0 by
    exact Polynomial.C_ne_zero.mpr (universalRowMatrix_ne_zero _))
  unfold umemura
  rw [mul_left_comm (Polynomial.C (universalRowMatrix (m+n)).det),h]
  have hc : Polynomial.C (universalRowMatrix (m+n)).det * Polynomial.C (umemuraUniversalFactor m n) =
      Polynomial.C (umemuraNormalization m n)*Polynomial.C (∏ j,universalColumnFactor m n j) := by
    rw [←Polynomial.C_mul,←Polynomial.C_mul]
    congr 1
    unfold umemuraUniversalFactor
    field_simp [universalRowMatrix_ne_zero (m+n)]
  rw [←mul_assoc (Polynomial.C (universalRowMatrix (m+n)).det) (Polynomial.C (umemuraUniversalFactor m n)),hc]
  ring

theorem umemura_reflect (m n : ℕ) (a : ℂ) :
    umemura m n a=umemura n m (-a-2*(m+n:ℕ)) := by
  by_cases hsum : 0<m+n
  · let c := umemuraUniversalFactor n m*blockReflectFactor m n/umemuraUniversalFactor m n
    have he : umemura n m (-a-2*(m+n:ℕ))=Polynomial.C c*umemura m n a := by
      apply Polynomial.funext
      intro z
      rw [umemura_eq_universal,umemura_eq_universal,Polynomial.eval_mul,Polynomial.eval_C,
        Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_C]
      have hparam : -a-2*((m+n:ℕ):ℂ)+(n+m-1:ℕ)=-(a+(m+n-1:ℕ))-2 := by
        push_cast [Nat.cast_sub (by omega : 1≤m+n),Nat.cast_sub (by omega : 1≤n+m)]
        ring
      rw [hparam,universalCharacter_reflect_det]
      unfold c
      field_simp [umemuraUniversalFactor_ne m n]
    have hl := congrArg Polynomial.leadingCoeff he
    rw [(umemura_monic n m _).leadingCoeff,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,
      (umemura_monic m n _).leadingCoeff,mul_one] at hl
    rw [←hl,Polynomial.C_1,one_mul] at he
    exact he.symm
  · obtain ⟨rfl,rfl⟩ : m=0 ∧ n=0 := by omega
    simp [umemura,umemuraNormalization,umemuraMatrix]

end
end LaguerreDiscriminant
