module
public import LaguerreRootFactor
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset
noncomputable section

/-- Generalized binomial polynomial evaluated at a complex parameter. -/
def genBinom (a : ℂ) (r : ℕ) : ℂ := (∏ i∈range r, (a-i))/(r.factorial:ℂ)

@[simp] theorem genBinom_zero (a : ℂ) : genBinom a 0=1 := by simp [genBinom]

/-- The generalized Laguerre polynomial in the paper's normalization (3.6). -/
def laguerre (D : ℕ) (α : ℂ) : ℂ[X] :=
    ∑ q∈range (D+1), monomial q ((-1:ℂ)^q/(q.factorial:ℂ)*genBinom (α+D) (D-q))

theorem coeff_laguerre (D : ℕ) (α : ℂ) (q : ℕ) :
    (laguerre D α).coeff q=
      if q≤D then (-1:ℂ)^q/(q.factorial:ℂ)*genBinom (α+D) (D-q) else 0 := by
  classical
  unfold laguerre
  rw [Polynomial.finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hq : q≤D
  · rw [Finset.sum_eq_single q]
    · simp [hq]
    · intro b hb hne
      simp [hne,Ne.symm hne]
    · intro hn
      exfalso
      exact hn (mem_range.mpr (by omega))
  · rw [if_neg hq]
    apply sum_eq_zero
    intro b hb
    have hne : b≠q := fun he => hq (by have := mem_range.mp hb; omega)
    simp [hne,Ne.symm hne]

theorem coeff_laguerre_top (D : ℕ) (α : ℂ) :
    (laguerre D α).coeff D=(-1:ℂ)^D/(D.factorial:ℂ) := by
  simp [coeff_laguerre]

theorem laguerre_natDegree (D : ℕ) (α : ℂ) : (laguerre D α).natDegree=D := by
  have hn : (laguerre D α).coeff D≠0 := by
    rw [coeff_laguerre_top]
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero D)
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro q hq
    rw [coeff_laguerre,if_neg (by omega)]
  · exact le_natDegree_of_ne_zero hn

theorem laguerre_leadingCoeff (D : ℕ) (α : ℂ) :
    (laguerre D α).leadingCoeff=(-1:ℂ)^D/(D.factorial:ℂ) := by
  rw [leadingCoeff,laguerre_natDegree,coeff_laguerre_top]

/-- Rectangular Wronskian normalization in equation (3.5). -/
def rectangularWronskian (m n : ℕ) (α : ℂ) : ℂ[X] :=
  Matrix.det (fun i j : Fin n => (Polynomial.derivative^[i.val]) (laguerre (m+j.val+1) α))

end
end LaguerreDiscriminant
