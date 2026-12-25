module
public import LaguerreMixedLeading
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

def oddDegrees {m n : ℕ} : Fin m ⊕ Fin n → ℕ :=
  Sum.elim (fun j : Fin m=>2*j.val+1) (fun j : Fin n=>2*j.val+1)

def oddColumns (m n : ℕ) (κ : ℂ) : Fin m ⊕ Fin n → ℂ[X] :=
  Sum.elim (fun j : Fin m=>(laguerre (2*j.val+1) κ).comp (Polynomial.C (1/2:ℂ)*X))
    (fun j : Fin n=>(laguerre (2*j.val+1) κ).comp (Polynomial.C (-1/2:ℂ)*X))

theorem oddColumns_degree (m n : ℕ) (κ : ℂ) (j : Fin m ⊕ Fin n) :
    (oddColumns m n κ j).natDegree=oddDegrees j := by
  rcases j with j|j
  · simp [oddColumns,oddDegrees,Polynomial.natDegree_comp,laguerre_natDegree,
      Polynomial.natDegree_C_mul (by norm_num : (1/2:ℂ)≠0)]
  · simp [oddColumns,oddDegrees,Polynomial.natDegree_comp,laguerre_natDegree,
      Polynomial.natDegree_C_mul (by norm_num : (-1/2:ℂ)≠0)]

theorem oddColumns_top_nonzero (m n : ℕ) (κ : ℂ) (j : Fin m ⊕ Fin n) :
    (oddColumns m n κ j).coeff (oddDegrees j) ≠ 0 := by
  rw [←oddColumns_degree,Polynomial.coeff_natDegree]
  apply Polynomial.leadingCoeff_ne_zero.mpr
  intro h
  have hz := oddColumns_degree m n κ j
  rw [h,Polynomial.natDegree_zero] at hz
  rcases j with j|j <;> simp [oddDegrees] at hz

theorem mixedLeftLead_odd_ne (m n : ℕ) (κ : ℂ) :
    (mixedLeftLead (oddColumns m n κ) oddDegrees).det ≠ 0 := by
  let col : Fin m → ℂ := fun j=>(-1/2:ℂ)^n*
    (oddColumns m n κ (Sum.inl j)).coeff (oddDegrees (m:=m) (n:=n) (Sum.inl j))
  let d : Fin m → ℕ := fun j=>2*j.val+1
  have hM : mixedLeftLead (oddColumns m n κ) oddDegrees =
      Matrix.of (fun i j : Fin m=>((d j).descFactorial i.val:ℂ)*col j) := by
    apply Matrix.ext
    intro i j
    simp [mixedLeftLead,col,d,oddDegrees] <;> ring
  rw [hM,scaled_falling_det]
  apply mul_ne_zero
  · apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j hij
    simp [d] at hij
    apply Fin.ext
    exact_mod_cast hij
  · exact Finset.prod_ne_zero_iff.mpr (fun j _=>mul_ne_zero (pow_ne_zero _ (by norm_num)) (oddColumns_top_nonzero m n κ _))

theorem mixedRightLead_odd_ne (m n : ℕ) (κ : ℂ) :
    (mixedRightLead (oddColumns m n κ) oddDegrees).det ≠ 0 := by
  let col : Fin n → ℂ := fun j=>(1/2:ℂ)^m*
    (oddColumns m n κ (Sum.inr j)).coeff (oddDegrees (m:=m) (n:=n) (Sum.inr j))
  let d : Fin n → ℕ := fun j=>2*j.val+1
  have hM : mixedRightLead (oddColumns m n κ) oddDegrees =
      Matrix.of (fun i j : Fin n=>((d j).descFactorial i.val:ℂ)*col j) := by
    apply Matrix.ext
    intro i j
    simp [mixedRightLead,col,d,oddDegrees] <;> ring
  rw [hM,scaled_falling_det]
  apply mul_ne_zero
  · apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j hij
    simp [d] at hij
    apply Fin.ext
    exact_mod_cast hij
  · exact Finset.prod_ne_zero_iff.mpr (fun j _=>mul_ne_zero (pow_ne_zero _ (by norm_num)) (oddColumns_top_nonzero m n κ _))

theorem mixedOdd_eq_umemura (m n : ℕ) (κ : ℂ) :
    mixedUntransformed (oddColumns m n κ) =
      (umemuraMatrix m n κ).submatrix (mixedOrder m n) (finSumFinEquiv : Fin m⊕Fin n≃Fin (m+n)) := by
  apply Matrix.ext
  intro i j
  rcases j with j|j
  · simp [mixedUntransformed,oddColumns,mixedRate,umemuraMatrix,umemuraColumn,umemuraRate, j.isLt]
  · simp [mixedUntransformed,oddColumns,mixedRate,umemuraMatrix,umemuraColumn,umemuraRate,
      Nat.not_lt.mpr (Nat.le_add_right m j.val)]

theorem mixedOdd_degree_exp (m n : ℕ) :
    mixedDegreeExp (oddDegrees (m:=m) (n:=n)) =
      (∑ i : Fin m,((i.val+1:ℕ):ℤ)) + (∑ j : Fin n,((j.val+1:ℕ):ℤ)) := by
  rw [mixedDegreeExp_eq]
  simp only [Fintype.sum_sum_type,oddDegrees,Sum.elim_inl,Sum.elim_inr,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  simp only [Finset.sum_add_distrib]
  ring_nf
  rw [←Finset.sum_mul,←Finset.sum_mul]
  ring

/-- All-index degree in sum-of-triangles form. -/
theorem umemura_degree_sum (m n : ℕ) (κ : ℂ) :
    ((umemura m n κ).natDegree:ℤ) =
      (∑ i : Fin m,((i.val+1:ℕ):ℤ)) + (∑ j : Fin n,((j.val+1:ℕ):ℤ)) := by
  have h := mixedUntransformed_degree (oddColumns m n κ) oddDegrees
    (fun j=>(oddColumns_degree m n κ j).le)
    (mul_ne_zero (mixedLeftLead_odd_ne m n κ) (mixedRightLead_odd_ne m n κ))
  rw [mixedOdd_eq_umemura,mixedOdd_degree_exp] at h
  have hs : ((umemuraMatrix m n κ).submatrix (mixedOrder m n)
      (finSumFinEquiv : Fin m⊕Fin n≃Fin (m+n))).det =
      Equiv.Perm.sign ((finSumFinEquiv : Fin m⊕Fin n≃Fin (m+n)).symm.trans (mixedOrder m n)) *
      (umemuraMatrix m n κ).det := by
    simpa only [Matrix.reindex_apply,Equiv.symm_symm] using Matrix.det_reindex (R:=ℂ[X]) (mixedOrder m n).symm (finSumFinEquiv : Fin m⊕Fin n≃Fin (m+n)).symm (umemuraMatrix m n κ)
  rw [hs] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign ((finSumFinEquiv : Fin m⊕Fin n≃Fin (m+n)).symm.trans (mixedOrder m n))) with hsign|hsign
  · rw [hsign] at h
    simp at h
    simpa [umemura,Polynomial.natDegree_C_mul (umemuraNormalization_ne_zero m n)] using h
  · rw [hsign] at h
    simp at h
    simpa [umemura,Polynomial.natDegree_C_mul (umemuraNormalization_ne_zero m n)] using h

theorem twice_fin_triangle (m : ℕ) :
    2*(∑ i : Fin m,((i.val+1:ℕ):ℤ)) = (m:ℤ)*(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_succ,Nat.cast_add,Nat.cast_one] at *
    linarith

/-- The exact degree asserted for the mixed generalized Umemura determinant. -/
theorem umemura_degree_triangular (m n : ℕ) (κ : ℂ) :
    2*(umemura m n κ).natDegree = m*(m+1)+n*(n+1) := by
  have h := umemura_degree_sum m n κ
  have hm := twice_fin_triangle m
  have hn := twice_fin_triangle n
  have h' : (2:ℤ)*((umemura m n κ).natDegree:ℤ) =
      (m:ℤ)*(m+1)+(n:ℤ)*(n+1) := by linarith
  exact_mod_cast h'

theorem umemura_degree (m n : ℕ) (κ : ℂ) :
    (umemura m n κ).natDegree = (m*(m+1)+n*(n+1))/2 := by
  have h := umemura_degree_triangular m n κ
  omega

theorem umemura_ne_zero_of_dim_pos (m n : ℕ) (κ : ℂ) (h : 0<m+n) :
    umemura m n κ ≠ 0 := by
  intro hz
  have hh := umemura_degree_triangular m n κ
  rw [hz,Polynomial.natDegree_zero,mul_zero] at hh
  have hm : m*(m+1)≥m := by nlinarith
  have hn : n*(n+1)≥n := by nlinarith
  omega

end
end LaguerreDiscriminant
