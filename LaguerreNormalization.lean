module
public import LaguerreShiftMatrix
public import Mathlib.Data.Fin.Rev
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

/-- Reversing n columns has the same sign as the product of alternating
column signs. Derive this from the ordinary Vandermonde determinant. -/
theorem reverse_sign (n : ℕ) :
    (((Equiv.Perm.sign (@Fin.revPerm n):ℤ):ℂ))=∏ j:Fin n,(-1:ℂ)^j.val := by
  let v : Fin n→ℂ := fun j => j.val
  let V := Matrix.vandermonde v
  have hV : V.det≠0 := by
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j hh
    apply Fin.ext
    dsimp [v] at hh
    exact_mod_cast hh
  have he : V.submatrix Fin.revPerm id = Matrix.vandermonde (fun i : Fin n => (-(v i))+((n-1:ℕ):ℂ)) := by
    apply Matrix.ext
    intro i j
    simp only [V,Matrix.submatrix_apply,Matrix.vandermonde_apply,id_eq,Fin.revPerm_apply]
    congr 1
    dsimp [v]
    have hi : i.val+1≤n := i.isLt
    have hn : 1≤n := by omega
    rw [Nat.cast_sub hi,Nat.cast_sub hn,Nat.cast_add,Nat.cast_one]
    ring
  have hscale : (Matrix.vandermonde fun i : Fin n => -(v i))=
      V*diagonal (fun j => (-1:ℂ)^j.val) := by
    apply Matrix.ext
    intro i j
    simp only [V,Matrix.mul_diagonal,Matrix.vandermonde_apply]
    rw [show -v i=(-1:ℂ)*v i by ring,mul_pow,mul_comm]
  have hs := Matrix.det_permute Fin.revPerm V
  rw [he,Matrix.det_vandermonde_add,hscale,Matrix.det_mul,Matrix.det_diagonal] at hs
  apply mul_right_cancel₀ hV
  simpa only [mul_comm V.det (∏ j:Fin n,(-1:ℂ)^j.val)] using hs.symm

theorem laguerreT_eq_rectangular (m n : ℕ) (μ : ℂ) :
    laguerreT m n μ=rectangularWronskian m n (μ+n) := by
  classical
  let M := wronskianMatrix fun j : Fin n =>
    (Polynomial.derivative^[j.val]) (laguerre (m+n) (μ+1))
  let P := shiftMatrix m n 0 (μ+n)
  let D : Fin n→ℂ[X] := fun j => Polynomial.C ((-1:ℂ)^j.rev.val)
  have he : M.submatrix id Fin.revPerm=P*diagonal D := by
    apply Matrix.ext
    intro i j
    simp only [M,wronskianMatrix,Matrix.submatrix_apply,Matrix.of_apply,id_eq,Fin.revPerm_apply,Matrix.mul_diagonal,P,shiftMatrix,D,shiftedColumn,Nat.sub_zero]
    rw [laguerre_iterated_derivative (m+n) j.rev.val (μ+1) (by have := j.rev.isLt;omega),Polynomial.iterate_derivative_C_mul]
    rw [show m+n-j.rev.val=m+j.val+1 by rw [Fin.val_rev];omega]
    have hv : (μ+1+(j.rev.val:ℂ))=μ+n-(j.val:ℂ) := by
      rw [Fin.val_rev,Nat.cast_sub (by omega : j.val+1≤n)]
      push_cast
      ring
    rw [hv,mul_comm]
  have hs := Matrix.det_permute' Fin.revPerm M
  rw [he,Matrix.det_mul,Matrix.det_diagonal] at hs
  have hsg : ((Equiv.Perm.sign (@Fin.revPerm n):ℤ):ℂ[X])=∏ j:Fin n,D j := by
    have h := congrArg Polynomial.C (reverse_sign n)
    rw [map_prod] at h
    rw [show Polynomial.C (((Equiv.Perm.sign (@Fin.revPerm n):ℤ):ℂ)) =
        ((Equiv.Perm.sign (@Fin.revPerm n):ℤ):ℂ[X]) by simp] at h
    rw [h]
    unfold D
    exact Fintype.prod_equiv Fin.revPerm _ _ (by intro j;simp)
  have hunit : ((Equiv.Perm.sign (@Fin.revPerm n):ℤ):ℂ[X])≠0 := by
    exact_mod_cast (Units.ne_zero (Equiv.Perm.sign (@Fin.revPerm n)))
  have hMP : M.det=P.det := by
    apply mul_left_cancel₀ hunit
    rw [←hs,←hsg,mul_comm]
  rw [laguerreT_eq_wronskian_of_derivatives]
  change M.det=_
  rw [hMP]
  exact shifted_wronskian_eq_rectangular m n (μ+n)

theorem laguerreT_degree (m n : ℕ) (μ : ℂ) :
    (laguerreT m n μ).natDegree=n*(m+1) := by
  rw [laguerreT_eq_rectangular]
  exact (rectangularWronskian_degree_lead m n _).1

theorem laguerreT_leadingCoeff (m n : ℕ) (μ : ℂ) :
    (laguerreT m n μ).leadingCoeff=(-1:ℂ)^(n*(2*m+n+1)/2)*
      ∏ j : Fin n,(j.val.factorial:ℂ)/((m+j.val+1).factorial:ℂ) := by
  rw [laguerreT_eq_rectangular]
  exact rectangularWronskian_leadingCoeff_formula m n _

end
end LaguerreDiscriminant
