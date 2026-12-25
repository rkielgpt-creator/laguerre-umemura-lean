module
public import LaguerreUmemuraDefinition
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.Basis
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix 
noncomputable section

abbrev PEnd := Module.End ℂ ℂ[X]

/-- The constant-coefficient shifted derivative, as an endomorphism. -/
def expDerivativeEnd (c : ℂ) : PEnd := Polynomial.derivative+c • 1

theorem expDerivativeEnd_apply (c : ℂ) (p : ℂ[X]) :
    expDerivativeEnd c p = expDerivative c p := by
  simp [expDerivativeEnd,expDerivative,Polynomial.smul_eq_C_mul]

theorem expDerivativeEnd_pow_apply (c : ℂ) (p : ℂ[X]) (k : ℕ) :
    (expDerivativeEnd c ^ k) p = ((expDerivative c)^[k]) p := by
  rw [Module.End.pow_apply]
  congr 1
  exact funext (expDerivativeEnd_apply c)

theorem expDerivativeEnd_shift (c d : ℂ) :
    expDerivativeEnd c+d • 1 = expDerivativeEnd (c+d) := by
  simp [expDerivativeEnd,add_smul,add_assoc]

def operatorEval (rate : ℂ) : ℂ[X] →ₐ[ℂ] PEnd := Polynomial.aeval (expDerivativeEnd rate)

theorem operatorEval_X (c : ℂ) : operatorEval c X = expDerivativeEnd c := by
  simp [operatorEval]

theorem operatorEval_X_add_C (c d : ℂ) :
    operatorEval c (X+Polynomial.C d) = expDerivativeEnd (c+d) := by
  rw [map_add,operatorEval_X,show operatorEval c (Polynomial.C d)=d • 1 by simp [operatorEval,Algebra.algebraMap_eq_smul_one]]
  exact expDerivativeEnd_shift c d

/-- A row polynomial vanishing to order n at the right rate and to order i
at the left rate. The resulting differential operator differentiates the
left polynomial at least i times and the right polynomial at least n times. -/
def leftHermiteRow (n i : ℕ) : ℂ[X] := X^n*(X+Polynomial.C (1/2:ℂ))^i

/-- The corresponding right row polynomial. -/
def rightHermiteRow (m j : ℕ) : ℂ[X] := X^j*(X+Polynomial.C (1/2:ℂ))^m

theorem leftHermite_at_left (n i : ℕ) :
    operatorEval (-1/2) (leftHermiteRow n i) =
    expDerivativeEnd (-1/2)^n * expDerivativeEnd 0^i := by
  simp only [leftHermiteRow,map_mul,map_pow,operatorEval_X,operatorEval_X_add_C]
  congr 2
  ring

theorem leftHermite_at_right (n i : ℕ) :
    operatorEval 0 (leftHermiteRow n i) =
    expDerivativeEnd 0^n * expDerivativeEnd (1/2)^i := by
  simp [leftHermiteRow,operatorEval_X,operatorEval_X_add_C]

theorem rightHermite_at_left (m j : ℕ) :
    operatorEval (-1/2) (rightHermiteRow m j) =
    expDerivativeEnd (-1/2)^j * expDerivativeEnd 0^m := by
  simp only [rightHermiteRow,map_mul,map_pow,operatorEval_X,operatorEval_X_add_C]
  congr 2
  ring

theorem rightHermite_at_right (m j : ℕ) :
    operatorEval 0 (rightHermiteRow m j) =
    expDerivativeEnd 0^j * expDerivativeEnd (1/2)^m := by
  simp [rightHermiteRow,operatorEval_X,operatorEval_X_add_C]

theorem expDerivative_degree_le (c : ℂ) (p : ℂ[X]) :
    (expDerivative c p).natDegree≤p.natDegree := by
  unfold expDerivative
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact (Polynomial.natDegree_derivative_le _).trans (Nat.sub_le _ _)
  · exact Polynomial.natDegree_C_mul_le _ _

theorem expDerivative_iterate_degree_le (c : ℂ) (p : ℂ[X]) (k : ℕ) :
    (((expDerivative c)^[k]) p).natDegree≤p.natDegree := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (expDerivative_degree_le _ _).trans ih

theorem expDerivative_coeff_top (c : ℂ) (p : ℂ[X]) (D : ℕ) (hD : p.natDegree≤D) :
    (expDerivative c p).coeff D = c*p.coeff D := by
  rw [expDerivative,Polynomial.coeff_add,Polynomial.coeff_derivative,Polynomial.coeff_C_mul,
    Polynomial.coeff_eq_zero_of_natDegree_lt (show p.natDegree<D+1 by omega)]
  simp

theorem expDerivative_iterate_coeff_top (c : ℂ) (p : ℂ[X]) (D : ℕ) (hD : p.natDegree≤D) (k : ℕ) :
    (((expDerivative c)^[k]) p).coeff D = c^k*p.coeff D := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',expDerivative_coeff_top _ _ _ ((expDerivative_iterate_degree_le c p k).trans hD),ih,pow_succ]
    ring

theorem expDerivativeEnd_zero : expDerivativeEnd 0 = Polynomial.derivative := by
  simp [expDerivativeEnd]

theorem derivative_iterate_natDegree_le (p : ℂ[X]) (i : ℕ) :
    ((Polynomial.derivative^[i]) p).natDegree≤p.natDegree-i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (Polynomial.natDegree_derivative_le _).trans (by omega)

theorem derivative_then_shifted_degree_bound (c : ℂ) (p : ℂ[X]) (i k : ℕ) :
    ((expDerivativeEnd c^k * expDerivativeEnd 0^i) p).natDegree ≤ p.natDegree-i := by
  rw [Module.End.mul_apply,expDerivativeEnd_pow_apply,expDerivativeEnd_zero,Module.End.pow_apply]
  exact (expDerivative_iterate_degree_le _ _ _).trans (derivative_iterate_natDegree_le _ _)

/-- Diagonal-block leading coefficient after confluent row transformation. -/
theorem derivative_then_shifted_top_coeff (c : ℂ) (p : ℂ[X]) (D i k : ℕ)
    (hD : p.natDegree≤D) (hi : i≤D) :
    ((expDerivativeEnd c^k * expDerivativeEnd 0^i) p).coeff (D-i) =
      c^k*(D.descFactorial i:ℂ)*p.coeff D := by
  rw [Module.End.mul_apply,expDerivativeEnd_pow_apply,expDerivativeEnd_zero,Module.End.pow_apply]
  rw [expDerivative_iterate_coeff_top _ _ _ ((derivative_iterate_natDegree_le _ _).trans (by omega)),
    Polynomial.coeff_iterate_derivative,Nat.sub_add_cancel hi,nsmul_eq_mul]
  ring

/-- Row coefficient matrix, with the high-degree columns listed before the
low-degree columns. The original ascending-column order differs by the
rectangle shuffle only. -/
def hermiteCoefficientMatrix (m n : ℕ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ :=
  Matrix.of fun i j =>
    let p := Sum.elim (fun r : Fin m=>leftHermiteRow n r.val)
      (fun r : Fin n=>rightHermiteRow m r.val) i
    let d := Sum.elim (fun r : Fin m=>n+r.val) (fun r : Fin n=>r.val) j
    p.coeff d

def hermiteCoefficientLeft (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => ((X+Polynomial.C (1/2:ℂ))^i.val).coeff j.val

def hermiteCoefficientRight (m n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (rightHermiteRow m i.val).coeff j.val

theorem hermiteCoefficientLeft_det (m : ℕ) : (hermiteCoefficientLeft m).det=1 := by
  classical
  have htri : (hermiteCoefficientLeft m).IsLowerTriangular := by
    intro i j hij
    unfold hermiteCoefficientLeft
    simp only [Matrix.of_apply]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    simpa [Polynomial.natDegree_pow_X_add_C] using hij
  rw [Matrix.det_of_isLowerTriangular _ htri]
  apply Finset.prod_eq_one
  intro i hi
  unfold hermiteCoefficientLeft
  simp only [Matrix.of_apply]
  have hmonic : Monic ((X+Polynomial.C (1/2:ℂ))^i.val) := (Polynomial.monic_X_add_C _).pow _
  simpa only [Polynomial.natDegree_pow_X_add_C] using hmonic.coeff_natDegree

theorem hermiteCoefficientRight_det (m n : ℕ) :
    (hermiteCoefficientRight m n).det=(1/2:ℂ)^(m*n) := by
  classical
  have htri : (hermiteCoefficientRight m n).IsUpperTriangular := by
    intro i j hij
    unfold hermiteCoefficientRight rightHermiteRow
    simp only [Matrix.of_apply,Polynomial.coeff_X_pow_mul']
    have hh : j.val < i.val := hij
    rw [if_neg (not_le_of_gt hh)]
  rw [Matrix.det_of_isUpperTriangular htri]
  calc
    _ = ∏ _i : Fin n, (1/2:ℂ)^m := by
      apply Finset.prod_congr rfl
      intro i hi
      unfold hermiteCoefficientRight rightHermiteRow
      simp [Polynomial.coeff_X_pow_mul',Polynomial.coeff_zero_eq_eval_zero]
    _ = _ := by simp [←pow_mul]

theorem hermiteCoefficientMatrix_det (m n : ℕ) :
    (hermiteCoefficientMatrix m n).det=(1/2:ℂ)^(m*n) := by
  classical
  let off : Matrix (Fin n) (Fin m) ℂ :=
    Matrix.of fun i j => (rightHermiteRow m i.val).coeff (n+j.val)
  have he : hermiteCoefficientMatrix m n =
      Matrix.fromBlocks (hermiteCoefficientLeft m) 0 off (hermiteCoefficientRight m n) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j
    · simp [hermiteCoefficientMatrix,hermiteCoefficientLeft,leftHermiteRow,Polynomial.coeff_X_pow_mul']
    · simp [hermiteCoefficientMatrix,leftHermiteRow,Polynomial.coeff_X_pow_mul',not_le.mpr j.isLt]
    · rfl
    · rfl
  rw [he,Matrix.det_fromBlocks_zero₁₂,hermiteCoefficientLeft_det,hermiteCoefficientRight_det,one_mul]

theorem operatorEval_apply_sum (c : ℂ) (p q : ℂ[X]) (N : ℕ) (hN : p.natDegree<N) :
    operatorEval c p q = ∑ i ∈ Finset.range N,
      Polynomial.C (p.coeff i)*(((expDerivative c)^[i]) q) := by
  unfold operatorEval
  rw [Polynomial.aeval_eq_sum_range' hN]
  simp only [LinearMap.sum_apply,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,
    one_mul,LinearMap.smul_apply,Polynomial.smul_eq_C_mul,expDerivativeEnd_pow_apply]

theorem hermiteRow_degrees (m n : ℕ) (i : Fin m ⊕ Fin n) :
    (Sum.elim (fun r : Fin m=>leftHermiteRow n r.val)
      (fun r : Fin n=>rightHermiteRow m r.val) i).natDegree < m+n := by
  rcases i with i|i
  · simp only [Sum.elim_inl,leftHermiteRow]
    apply (Polynomial.natDegree_mul_le).trans_lt
    rw [Polynomial.natDegree_X_pow,Polynomial.natDegree_pow_X_add_C]
    omega
  · simp only [Sum.elim_inr,rightHermiteRow]
    apply (Polynomial.natDegree_mul_le).trans_lt
    rw [Polynomial.natDegree_X_pow,Polynomial.natDegree_pow_X_add_C]
    omega

theorem expDerivativeEnd_commute (c d : ℂ) : Commute (expDerivativeEnd c) (expDerivativeEnd d) := by
  show expDerivativeEnd c*expDerivativeEnd d = expDerivativeEnd d*expDerivativeEnd c
  apply LinearMap.ext
  intro p
  rw [Module.End.mul_apply,Module.End.mul_apply,expDerivativeEnd_apply,expDerivativeEnd_apply,expDerivativeEnd_apply,expDerivativeEnd_apply]
  unfold expDerivative
  simp [Polynomial.derivative_add,Polynomial.derivative_mul]
  ring

theorem shift_then_derivative_degree_bound (c : ℂ) (p : ℂ[X]) (i k : ℕ) :
    ((expDerivativeEnd 0^i * expDerivativeEnd c^k) p).natDegree≤p.natDegree-i := by
  rw [(expDerivativeEnd_commute 0 c).pow_pow i k |>.eq]
  exact derivative_then_shifted_degree_bound c p i k

theorem shift_then_derivative_top_coeff (c : ℂ) (p : ℂ[X]) (D i k : ℕ)
    (hD : p.natDegree≤D) (hi : i≤D) :
    ((expDerivativeEnd 0^i * expDerivativeEnd c^k) p).coeff (D-i) =
      c^k*(D.descFactorial i:ℂ)*p.coeff D := by
  rw [(expDerivativeEnd_commute 0 c).pow_pow i k |>.eq]
  exact derivative_then_shifted_top_coeff c p D i k hD hi

end
end LaguerreDiscriminant
