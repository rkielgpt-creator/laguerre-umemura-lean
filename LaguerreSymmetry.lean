module
public import LaguerreComplement
public import LaguerreSpecialization
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

def toeplitzRect {R : Type*} [CommRing R] (k n : ℕ) (f : PowerSeries R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if j.val  ≤  k+i.val then PowerSeries.coeff (k+i.val-j.val) f else 0

theorem toeplitzRect_complement (k n : ℕ) (a z : ℂ) :
    (toeplitzRect n k (laguerreSeries (-a) (-z))).det =
      (splitSign k n:ℂ)*(toeplitzRect k n (laguerreSeries a z)).det := by
  let A := lowerToeplitz (k+n) (laguerreSeries a z)
  let B := lowerToeplitz (k+n) (laguerreSeries (-a) (-z))
  have hBA : B*A=1 := by
    simpa [A,B] using laguerreToeplitz_inverse (k+n) (-a) (-z)
  have hB : B.det=1 := by
    apply lowerToeplitz_det
    rw [laguerreSeries_coeff]
    simp [laguerre]
  have hh := complement_offdiag A B hBA hB
  have hA : A.submatrix (fun i : Fin n => splitKN k n (Sum.inr i))
      (fun j : Fin n => splitNK k n (Sum.inl j)) = toeplitzRect k n (laguerreSeries a z) := by
    apply Matrix.ext
    intro i j
    simp [A,lowerToeplitz_apply,splitKN_inr,splitNK_inl,toeplitzRect] <;> rfl
  have hB' : B.submatrix (fun i : Fin k => splitNK k n (Sum.inr i))
      (fun j : Fin k => splitKN k n (Sum.inl j)) = toeplitzRect n k (laguerreSeries (-a) (-z)) := by
    apply Matrix.ext
    intro i j
    simp [B,lowerToeplitz_apply,splitKN_inl,splitNK_inr,toeplitzRect] <;> rfl
  rwa [hA,hB'] at hh

def wronskianSign (n : ℕ) : ℂ := ∏ i : Fin n, (-1:ℂ)^i.val

theorem wronskianSign_sq (n : ℕ) : wronskianSign n*wronskianSign n=1 := by
  rw [wronskianSign,←Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i hi
  rw [←mul_pow]
  norm_num

theorem wronskianSign_ne_zero (n : ℕ) : wronskianSign n≠0 := by
  intro h
  have hh := wronskianSign_sq n
  rw [h,zero_mul] at hh
  exact zero_ne_one hh

/-- The actual Hankel determinant equals a signed off-diagonal Toeplitz minor. -/
theorem laguerreT_eval_toeplitz (m n : ℕ) (μ z : ℂ) :
    (laguerreT m n μ).eval z =
      wronskianSign n*(toeplitzRect (m+1) n (laguerreSeries (μ+n+m+1) z)).det := by
  rw [laguerreT_eq_rectangular,←shifted_wronskian_eq_rectangular]
  let f : ℂ[X]→+* ℂ := Polynomial.evalRingHom z
  change f (shiftMatrix m n 0 (μ+n)).det = _
  rw [RingHom.map_det]
  let C : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (-1:ℂ)^i.val)
  let T := toeplitzRect (m+1) n (laguerreSeries (μ+n+m+1) z)
  have hM : f.mapMatrix (shiftMatrix m n 0 (μ+n))=C*T.transpose := by
    apply Matrix.ext
    intro i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,shiftMatrix,wronskianMatrix,Matrix.of_apply,
      shiftedColumn,Nat.sub_zero,C,Matrix.diagonal_mul,Matrix.transpose_apply,T,toeplitzRect]
    by_cases h : i.val  ≤  m+j.val+1
    · rw [if_pos (by omega : i.val ≤ m+1+j.val),laguerre_iterated_derivative _ _ _ h,
        laguerreSeries_coeff]
      simp only [f,Polynomial.coe_evalRingHom,Polynomial.eval_mul,Polynomial.eval_C]
      rw [show m+1+j.val-i.val=m+j.val+1-i.val by omega]
      congr 2
      rw [Nat.cast_sub h]
      push_cast
      ring
    · rw [if_neg (by omega : ¬i.val ≤ m+1+j.val),mul_zero]
      rw [Polynomial.iterate_derivative_eq_zero (by rw [laguerre_natDegree]; omega),map_zero]
  rw [hM,Matrix.det_mul,Matrix.det_transpose]
  simp [C,T,Matrix.det_diagonal,wronskianSign]

def symmetryFactor (m n : ℕ) : ℂ :=
    wronskianSign n*(splitSign (m+1) n:ℂ)*wronskianSign (m+1)

theorem symmetryFactor_ne_zero (m n : ℕ) : symmetryFactor m n≠0 := by
  apply mul_ne_zero (mul_ne_zero (wronskianSign_ne_zero n) _) (wronskianSign_ne_zero (m+1))
  exact_mod_cast splitSign_ne_zero (m+1) n

/-- Laguerre rectangular transposition symmetry with an explicitly nonzero
constant sign. The sign is independent of both complex parameters. -/
theorem laguerreT_eval_symmetry (m n : ℕ) (hn : 0<n) (μ z : ℂ) :
    (laguerreT (n-1) (m+1) (-μ-2*(n+m+1:ℕ))).eval (-z) =
      symmetryFactor m n*(laguerreT m n μ).eval z := by
  rw [laguerreT_eval_toeplitz,laguerreT_eval_toeplitz]
  rw [show n-1+1=n by omega]
  have he : -μ-2*((n+m+1:ℕ):ℂ)+(m+1:ℕ)+(n-1:ℕ)+1=-(μ+n+m+1) := by
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
    ring
  rw [he,toeplitzRect_complement]
  unfold symmetryFactor
  have hs := wronskianSign_sq n
  linear_combination -((wronskianSign (m+1))*((splitSign (m+1) n:ℤ):ℂ)*
    (toeplitzRect (m+1) n (laguerreSeries (μ+n+m+1) z)).det)*hs

end
end LaguerreDiscriminant
