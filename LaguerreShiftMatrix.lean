module
public import LaguerreIdentities
public import Mathlib.LinearAlgebra.Matrix.Block
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

/-- Interpolating shift stages: after r stages the parameter of column j
has been raised up to the common target, except if j>r. -/
def shiftedColumn (m r j : ℕ) (α : ℂ) :=
    laguerre (m+j+1) (α-((j-r:ℕ):ℂ))

def shiftMatrix (m n r : ℕ) (α : ℂ) : Matrix (Fin n) (Fin n) ℂ[X] :=
    wronskianMatrix fun j => shiftedColumn m r j.val α

theorem shiftedColumn_stable {m r j : ℕ} (α : ℂ) (h : j≤r) :
    shiftedColumn m (r+1) j α=shiftedColumn m r j α := by
  unfold shiftedColumn
  rw [Nat.sub_eq_zero_of_le h,Nat.sub_eq_zero_of_le (by omega : j≤r+1)]

theorem shiftedColumn_step {m r j : ℕ} (α : ℂ) (h : r<j) :
    shiftedColumn m (r+1) j α=shiftedColumn m r j α+shiftedColumn m r (j-1) α := by
  unfold shiftedColumn
  have hparam : (α-((j-(r+1):ℕ):ℂ))-1=α-((j-r:ℕ):ℂ) := by
    rw [show j-r=(j-(r+1))+1 by omega]
    push_cast
    ring
  have hparam' : α-((j-1-r:ℕ):ℂ)=α-((j-(r+1):ℕ):ℂ) := by
    rw [show j-1-r=j-(r+1) by omega]
  have hdegree : m+(j-1)+1=m+j := by omega
  rw [hparam',hdegree,← hparam]
  have hh := laguerre_param_shift (m+j) (α-((j-(r+1):ℕ):ℂ))
  linear_combination -hh

theorem iterate_derivative_add' (k : ℕ) (p q : ℂ[X]) :
    (Polynomial.derivative^[k]) (p+q)=(Polynomial.derivative^[k]) p+(Polynomial.derivative^[k]) q := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Polynomial.derivative_add,Function.iterate_succ_apply',Function.iterate_succ_apply']

def shiftMove (n r : ℕ) : Matrix (Fin n) (Fin n) ℂ[X] :=
  Matrix.of fun i j => (if i=j then 1 else 0)+(if r<j.val ∧ i.val+1=j.val then 1 else 0)

theorem shiftMove_det (n r : ℕ) : (shiftMove n r).det=1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [shiftMove]
  · intro i j hij
    have hne : i≠j := hij.ne'
    have hn : ¬(i.val+1=j.val) := by
      change j.val < i.val at hij
      omega
    simp [shiftMove,hne,hn]

theorem shiftMatrix_step (m n r : ℕ) (α : ℂ) :
    shiftMatrix m n (r+1) α=shiftMatrix m n r α*shiftMove n r := by
  classical
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply]
  simp only [shiftMove,Matrix.of_apply,mul_add,Finset.sum_add_distrib]
  have hdiag : (∑ x : Fin n, shiftMatrix m n r α i x*(if x=j then 1 else 0))=shiftMatrix m n r α i j := by
    simp
  rw [hdiag]
  by_cases hj : r<j.val
  · let k : Fin n := ⟨j.val-1,by omega⟩
    have heq : k.val+1=j.val := by dsimp [k];omega
    rw [Finset.sum_eq_single k]
    · simp only [hj,heq,and_self,if_true,mul_one]
      unfold shiftMatrix wronskianMatrix
      simp only [Matrix.of_apply]
      rw [shiftedColumn_step α hj,iterate_derivative_add']
    · intro b hb hbk
      have hne : b.val+1≠j.val := by
        intro he
        apply hbk
        apply Fin.ext
        dsimp [k]
        omega
      simp [hne]
    · simp
  · simp only [hj,false_and,if_false,mul_zero,Finset.sum_const_zero,add_zero]
    unfold shiftMatrix wronskianMatrix
    simp only [Matrix.of_apply]
    rw [shiftedColumn_stable α (by omega : j.val≤r)]

theorem shiftMatrix_det_const (m n r : ℕ) (α : ℂ) :
    (shiftMatrix m n r α).det=(shiftMatrix m n 0 α).det := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [shiftMatrix_step,Matrix.det_mul,shiftMove_det,mul_one,ih]

theorem shifted_wronskian_eq_rectangular (m n : ℕ) (α : ℂ) :
    (shiftMatrix m n 0 α).det=rectangularWronskian m n α := by
  rw [←shiftMatrix_det_const m n n α]
  unfold shiftMatrix wronskianMatrix rectangularWronskian
  congr 1
  apply Matrix.ext
  intro i j
  simp [Matrix.of_apply,shiftedColumn,Nat.sub_eq_zero_of_le (Nat.le_of_lt j.isLt)]

end
end LaguerreDiscriminant
