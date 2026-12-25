module
public import LaguerreMinorOrder
public import Mathlib.Data.Fin.Tuple.Sort
@[expose] public section
namespace LaguerreDiscriminant
open Matrix Finset Function
open scoped BigOperators
noncomputable section

/-- A tuple of distinct column indices has a unique strictly increasing
reordering and a unique permutation restoring the original order. -/
def sortInjectionEquiv (n d : ℕ) :
    {f : Fin n→Fin d // Function.Injective f} ≃
      {g : Fin n→Fin d // StrictMono g} × Equiv.Perm (Fin n) where
  toFun f := (⟨f.val ∘ Tuple.sort f.val,
      (Tuple.monotone_sort f.val).strictMono_of_injective (f.property.comp (Tuple.sort f.val).injective)⟩,
      (Tuple.sort f.val).symm)
  invFun p := ⟨p.1.val ∘ p.2,p.1.property.injective.comp p.2.injective⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    simp [Function.comp_def]
  right_inv p := by
    obtain ⟨⟨g,hg⟩,σ⟩ := p
    have hsort : (g ∘ σ) ∘ Tuple.sort (g ∘ σ)=g := by
      rw [Tuple.comp_perm_comp_sort_eq_comp_sort,Tuple.sort_eq_refl_iff_monotone.mpr hg.monotone]
      rfl
    apply Prod.ext
    · apply Subtype.ext
      exact hsort
    · apply Equiv.ext
      intro i
      apply hg.injective
      have hh := congrFun hsort ((Tuple.sort (g ∘ σ)).symm i)
      simpa [Function.comp_def] using hh.symm

variable {R : Type*} [CommRing R]

/-- Direct expansion of the rectangular product determinant, before grouping
tuples by their sorted index set. -/
theorem rectangular_det_expansion {n d : ℕ} (A : Matrix (Fin n) (Fin d) R)
    (B : Matrix (Fin d) (Fin n) R) :
    (A*B).det=∑ f : Fin n→Fin d,(A.submatrix id f).det * ∏ i : Fin n,B (f i) i := by
  classical
  calc
    (A*B).det = ∑ f : Fin n→Fin d, ∑ σ : Equiv.Perm (Fin n),
      (Equiv.Perm.sign σ:ℤ)*∏ i : Fin n,A (σ i) (f i)*B (f i) i := by
        simp only [Matrix.det_apply',Matrix.mul_apply,Finset.prod_univ_sum,Finset.mul_sum,Fintype.piFinset_univ]
        rw [Finset.sum_comm]
    _ = _ := by
        simp only [Matrix.det_apply',Matrix.submatrix_apply,id_eq,Finset.prod_mul_distrib,mul_assoc,Finset.sum_mul]

theorem rectangular_det_injective {n d : ℕ} (A : Matrix (Fin n) (Fin d) R)
    (B : Matrix (Fin d) (Fin n) R) :
    (A*B).det=∑ f : {f : Fin n→Fin d // Function.Injective f},
      (A.submatrix id f.val).det * ∏ i : Fin n,B (f.val i) i := by
  classical
  rw [rectangular_det_expansion]
  let g (f : Fin n→Fin d) : R := (A.submatrix id f).det * ∏ i : Fin n,B (f i) i
  change ∑ f,g f = ∑ f : {f : Fin n→Fin d // Function.Injective f},g f.val
  have hzero : ∀ f : Fin n→Fin d, ¬Function.Injective f → g f=0 := by
    intro f hf
    unfold Function.Injective at hf
    push_neg at hf
    obtain ⟨i,j,hij,hne⟩ := hf
    have hdet : (A.submatrix id f).det=0 := Matrix.det_zero_of_column_eq hne (by
      intro x; simp [Matrix.submatrix_apply,hij])
    simp [g,hdet]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ Function.Injective g]
  have hsum : ∑ f∈Finset.univ.filter (fun f : Fin n→Fin d => ¬Function.Injective f),g f=0 := by
    apply Finset.sum_eq_zero
    intro f hf
    exact hzero f (Finset.mem_filter.mp hf).2
  rw [hsum,add_zero]
  exact Finset.sum_subtype _ (by simp) _

/-- Cauchy–Binet for rectangular matrices, grouped by strictly increasing
index lists rather than arbitrary ordered tuples. -/
theorem rectangular_cauchy_binet {n d : ℕ} (A : Matrix (Fin n) (Fin d) R)
    (B : Matrix (Fin d) (Fin n) R) :
    (A*B).det=∑ q : {q : Fin n→Fin d // StrictMono q},
      (A.submatrix id q.val).det * (B.submatrix q.val id).det := by
  classical
  rw [rectangular_det_injective]
  let e := sortInjectionEquiv n d
  have hsum := Fintype.sum_equiv e.symm
    (fun p : {q : Fin n→Fin d // StrictMono q} × Equiv.Perm (Fin n) =>
       (A.submatrix id (p.1.val ∘ p.2)).det * ∏ i : Fin n,B ((p.1.val ∘ p.2) i) i)
    (fun f : {f : Fin n→Fin d // Function.Injective f} =>
       (A.submatrix id f.val).det * ∏ i : Fin n,B (f.val i) i) (fun p => rfl)
  rw [←hsum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro q _
  change (∑ σ : Equiv.Perm (Fin n), (A.submatrix id (q.val ∘ σ)).det * ∏ i : Fin n,B ((q.val ∘ σ) i) i) =
      (A.submatrix id q.val).det * (B.submatrix q.val id).det
  rw [Matrix.det_apply' (B.submatrix q.val id),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have he : A.submatrix id (q.val ∘ σ) = (A.submatrix id q.val).submatrix id σ := rfl
  rw [he,Matrix.det_permute']
  simp only [Matrix.submatrix_apply,id_eq,Function.comp_apply]
  ring

end
end LaguerreDiscriminant
