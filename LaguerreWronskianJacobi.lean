module
public import LaguerreMasudaOrbit
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

theorem polynomial_det_derivative_cols {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ[X]) :
    A.det.derivative=∑ j, (A.updateCol j fun i=>(A i j).derivative).det := by
  classical
  simp only [Matrix.det_apply',Polynomial.derivative_sum,Polynomial.derivative_intCast_mul,
    Polynomial.derivative_prod_finset,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  rw [←Finset.prod_erase_mul Finset.univ
    (fun i=>(A.updateCol j fun l=>(A l j).derivative) (e i) i) (Finset.mem_univ j)]
  simp only [Matrix.updateCol_apply,ite_true]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp [Finset.ne_of_mem_erase hi]

theorem polynomial_det_derivative_rows {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ[X]) :
    A.det.derivative=∑ i, (A.updateRow i fun j=>(A i j).derivative).det := by
  have h:=polynomial_det_derivative_cols A.transpose
  rw [Matrix.det_transpose] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [←Matrix.det_transpose]
  congr 1
  ext j l
  simp [Matrix.updateCol_apply,Matrix.updateRow_apply,Matrix.transpose_apply]

theorem det_weighted_row_sum {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ[X])
    (c : Fin k→ℂ[X]) :
    (∑ i, (A.updateRow i fun j=>c j*A i j).det)=(∑ j,c j)*A.det := by
  classical
  simp only [Matrix.det_apply',Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  rw [←Finset.mul_sum]
  have hprod : ∀ i:Fin k, (∏ j,(A.updateRow i fun l=>c l*A i l) (e j) j)=
      c (e.symm i)*(∏ j,A (e j) j) := by
    intro i
    rw [←Finset.prod_erase_mul Finset.univ (fun j=>(A.updateRow i fun l=>c l*A i l) (e j) j)
      (Finset.mem_univ (e.symm i))]
    rw [←Finset.prod_erase_mul Finset.univ (fun j=>A (e j) j) (Finset.mem_univ (e.symm i))]
    simp only [Matrix.updateRow_apply,Equiv.apply_symm_apply,ite_true]
    have he : (∏ j∈Finset.univ.erase (e.symm i),(A.updateRow i fun l=>c l*A i l) (e j) j) =
        ∏ j∈Finset.univ.erase (e.symm i),A (e j) j := by
      apply Finset.prod_congr rfl
      intro j hj
      have hn : e j≠i := by
        intro hh
        apply Finset.ne_of_mem_erase hj
        exact (e.eq_symm_apply).mpr hh
      simp [Matrix.updateRow_apply,hn]
    simp only [Matrix.updateRow_apply] at he
    rw [he]
    ring
  simp_rw [hprod,←Finset.sum_mul]
  have hs : (∑ i,c (e.symm i))=∑ i,c i := Equiv.sum_comp e.symm c
  rw [hs]
  ring

/-- Gauge-polynomial Wronskian of arbitrary constant exponential rates,
with an arbitrary finite set of differentiation row orders. -/
def expWrMatrix {k : ℕ} (c : Fin k→ℂ) (p : Fin k→ℂ[X]) (r : Fin k→ℕ) :
    Matrix (Fin k) (Fin k) ℂ[X] :=
  Matrix.of fun i j=>(expDerivative (c j))^[r i] (p j)

theorem expWr_lastrow_derivative {k : ℕ} (c : Fin (k+1)→ℂ) (p : Fin (k+1)→ℂ[X]) :
    (expWrMatrix c p Fin.val).det.derivative+
      Polynomial.C (∑ j,c j)*(expWrMatrix c p Fin.val).det =
      ((expWrMatrix c p Fin.val).updateRow (Fin.last k)
        fun j=>(expDerivative (c j))^[k+1] (p j)).det := by
  classical
  let A:=expWrMatrix c p Fin.val
  let next:=fun i : Fin (k+1)=>fun j : Fin (k+1)=>(expDerivative (c j))^[i.val+1] (p j)
  have he : ∀ i j, next i j = (A i j).derivative+Polynomial.C (c j)*A i j := by
    intro i j
    simp [next,A,expWrMatrix,Function.iterate_succ_apply',expDerivative]
  have hsum : (∑ i:Fin (k+1),(A.updateRow i (next i)).det)=
      A.det.derivative+Polynomial.C (∑ j,c j)*A.det := by
    simp_rw [show ∀ i, next i=(fun j=>(A i j).derivative)+(fun j=>Polynomial.C (c j)*A i j) by
      intro i; funext j; exact he i j,Matrix.det_updateRow_add,Finset.sum_add_distrib]
    rw [←polynomial_det_derivative_rows,det_weighted_row_sum,←map_sum]
  rw [←hsum,Finset.sum_eq_single (Fin.last k)]
  · rfl
  · intro i _ hi
    have hilt : i.val<k := by
      have hi' := i.isLt
      by_contra hn
      apply hi
      apply Fin.ext
      simp
      omega
    let j : Fin (k+1):=⟨i.val+1,by omega⟩
    have hn : i≠j := by intro h; have hh:=congrArg Fin.val h; dsimp [j] at hh; omega
    have hrow : next i=A j := by funext l; rfl
    rw [hrow,Matrix.det_updateRow_eq_zero hn.symm]
  · simp

theorem polynomial_jacobiOrdered {k : ℕ} (M : Matrix (Fin (k+2)) (Fin (k+2)) ℂ[X])
    (p c : Fin (k+2)) (q d : Fin (k+1)) (hp : p.val≤q.val) (hc : c.val≤d.val) :
    M.det*(M.submatrix (p.succAbove∘q.succAbove) (c.succAbove∘d.succAbove)).det =
      (M.submatrix p.succAbove c.succAbove).det*
      (M.submatrix (p.succAbove q).succAbove (c.succAbove d).succAbove).det -
      (M.submatrix p.succAbove (c.succAbove d).succAbove).det*
      (M.submatrix (p.succAbove q).succAbove c.succAbove).det := by
  apply Polynomial.funext
  intro z
  simp only [Polynomial.eval_mul,Polynomial.eval_sub]
  have h:=jacobiOrdered (M.map (Polynomial.evalRingHom z)) p c q d hp hc
  simp only [Matrix.submatrix_map] at h
  have hm {l : ℕ} (B : Matrix (Fin l) (Fin l) ℂ[X]) :
      B.det.eval z=(B.map (Polynomial.evalRingHom z)).det :=
    (Polynomial.evalRingHom z).map_det B
  simpa only [←hm] using h

def expWr {k : ℕ} (c : Fin k→ℂ) (p : Fin k→ℂ[X]) : ℂ[X] :=
  (expWrMatrix c p Fin.val).det

theorem expWr_jacobi {k : ℕ}
    (c : Fin (k+2)→ℂ) (p : Fin (k+2)→ℂ[X])
    (u : Fin (k+2)) (v : Fin (k+1)) (hu : u.val≤v.val) :
    expWr c p * expWr (c∘u.succAbove∘v.succAbove) (p∘u.succAbove∘v.succAbove) =
      ((expWr (c∘u.succAbove) (p∘u.succAbove)).derivative+
        Polynomial.C (∑ j,c (u.succAbove j))*expWr (c∘u.succAbove) (p∘u.succAbove))*
        expWr (c∘(u.succAbove v).succAbove) (p∘(u.succAbove v).succAbove)-
      ((expWr (c∘(u.succAbove v).succAbove) (p∘(u.succAbove v).succAbove)).derivative+
        Polynomial.C (∑ j,c ((u.succAbove v).succAbove j))*expWr (c∘(u.succAbove v).succAbove) (p∘(u.succAbove v).succAbove))*
        expWr (c∘u.succAbove) (p∘u.succAbove) := by
  let M:=expWrMatrix c p Fin.val
  let row : Fin (k+2):=⟨k,by omega⟩
  let q : Fin (k+1):=Fin.last k
  have hRow : row.succAbove q=Fin.last (k+1) := by
    apply Fin.ext
    simp [row,q,succAbove_val_general]
  have h1 (j : Fin (k+2)) :
      M.submatrix row.succAbove j.succAbove =
        (expWrMatrix (c∘j.succAbove) (p∘j.succAbove) Fin.val).updateRow (Fin.last k)
          (fun l=>(expDerivative (c (j.succAbove l)))^[k+1] (p (j.succAbove l))) := by
    ext i l
    simp only [M,expWrMatrix,Matrix.of_apply,Matrix.submatrix_apply,Function.comp_apply,Matrix.updateRow_apply,
      succAbove_val_general,row,Fin.val_mk]
    by_cases hi : i=Fin.last k
    · subst i; simp
    · have hlt : i.val<k := by
        have hi' := i.isLt
        by_contra hh
        apply hi
        apply Fin.ext
        simp
        omega
      rw [if_pos hlt,if_neg hi]
  have h2 (j : Fin (k+2)) :
      M.submatrix (Fin.last (k+1)).succAbove j.succAbove =
        expWrMatrix (c∘j.succAbove) (p∘j.succAbove) Fin.val := by
    ext i l
    simp [M,expWrMatrix,Fin.succAbove_last]
  have h3 :
      M.submatrix (row.succAbove∘q.succAbove) (u.succAbove∘v.succAbove) =
        expWrMatrix (c∘u.succAbove∘v.succAbove) (p∘u.succAbove∘v.succAbove) Fin.val := by
    ext i j
    simp only [M,expWrMatrix,Matrix.of_apply,Matrix.submatrix_apply,Function.comp_apply,q,Fin.succAbove_last,
      Fin.val_castSucc,succAbove_val_general,row,Fin.val_mk]
    rw [if_pos i.isLt]
  have h:=polynomial_jacobiOrdered M row u q v (by rfl) hu
  rw [hRow,h1,h1,h2,h2,h3] at h
  unfold expWr
  have hd1 := expWr_lastrow_derivative (c∘u.succAbove) (p∘u.succAbove)
  have hd2 := expWr_lastrow_derivative (c∘(u.succAbove v).succAbove) (p∘(u.succAbove v).succAbove)
  simp only [Function.comp_apply] at hd1 hd2
  rw [hd1,hd2]
  exact h

end
end LaguerreDiscriminant
