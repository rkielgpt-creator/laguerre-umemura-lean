module
public import LaguerreUmemuraMonic
public import LaguerreIdentities
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

def signedLaguerre (k : ℤ) (a : ℂ) : ℂ[X] :=
  if 0≤k then laguerre k.toNat a else 0

theorem signedLaguerre_nat (k : ℕ) (a : ℂ) :
    signedLaguerre k a = laguerre k a := by simp [signedLaguerre]

theorem signedLaguerre_neg {k : ℤ} (a : ℂ) (h : k<0) :
    signedLaguerre k a = 0 := by simp [signedLaguerre,not_le.mpr h]

theorem signedLaguerre_derivative (k : ℤ) (a : ℂ) :
    (signedLaguerre k a).derivative = -signedLaguerre (k-1) (a+1) := by
  by_cases h : 0≤k
  · lift k to ℕ using h
    cases k with
    | zero => simp [signedLaguerre,laguerre]
    | succ k =>
      rw [signedLaguerre_nat,laguerre_derivative_succ]
      rw [show ((k+1:ℕ):ℤ)-1=(k:ℤ) by omega,signedLaguerre_nat]
  · rw [signedLaguerre_neg a (by omega),signedLaguerre_neg _ (by omega)]
    simp

theorem signedLaguerre_pascal (k : ℤ) (a : ℂ) :
    signedLaguerre k a + signedLaguerre (k-1) (a+1) =
      signedLaguerre k (a+1) := by
  by_cases h : 0≤k
  · lift k to ℕ using h
    cases k with
    | zero => simp [signedLaguerre,laguerre]
    | succ k =>
      rw [signedLaguerre_nat,signedLaguerre_nat,
        show ((k+1:ℕ):ℤ)-1=(k:ℤ) by omega,signedLaguerre_nat]
      have hp := laguerre_param_shift k (a+1)
      rw [show a+1-1=a by ring] at hp
      linear_combination hp
  · rw [signedLaguerre_neg a (by omega),signedLaguerre_neg _ (by omega),signedLaguerre_neg _ (by omega)]
    simp

def signedScaled (s : ℂ) (k : ℤ) (a : ℂ) : ℂ[X] :=
  (signedLaguerre k a).comp (Polynomial.C s*X)

theorem signedScaled_derivative (s : ℂ) (k : ℤ) (a : ℂ) :
    (signedScaled s k a).derivative =
      Polynomial.C (-s)*signedScaled s (k-1) (a+1) := by
  simp only [signedScaled,Polynomial.derivative_comp,signedLaguerre_derivative,
    Polynomial.neg_comp,Polynomial.derivative_C_mul_X,Polynomial.C_neg]
  ring

theorem signedScaled_pascal (s : ℂ) (k : ℤ) (a : ℂ) :
    signedScaled s k a+signedScaled s (k-1) (a+1)=signedScaled s k (a+1) := by
  unfold signedScaled
  rw [←Polynomial.add_comp,signedLaguerre_pascal]

theorem signedScaled_pivot (s : ℂ) (k : ℤ) (a : ℂ) :
    expDerivativeEnd (-s) (signedScaled s k a)=
      Polynomial.C (-s)*signedScaled s k (a+1) := by
  rw [expDerivativeEnd_apply,expDerivative,signedScaled_derivative,←mul_add,
    add_comm (signedScaled s (k-1) (a+1)),signedScaled_pascal]

theorem signedScaled_derivative_pow (s : ℂ) (k : ℤ) (a : ℂ) (i : ℕ) :
    (expDerivativeEnd 0^i) (signedScaled s k a)=
      Polynomial.C ((-s)^i)*signedScaled s (k-i) (a+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply,ih]
    rw [expDerivativeEnd_zero_apply,Polynomial.derivative_C_mul,signedScaled_derivative,
      ←mul_assoc,←Polynomial.C_mul]
    congr 2 <;> push_cast <;> ring

theorem signedScaled_pivot_pow (s : ℂ) (k : ℤ) (a : ℂ) (i : ℕ) :
    (expDerivativeEnd (-s)^i) (signedScaled s k a)=
      Polynomial.C ((-s)^i)*signedScaled s k (a+i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ',Module.End.mul_apply,ih]
    rw [←Polynomial.smul_eq_C_mul,map_smul,signedScaled_pivot,Polynomial.smul_eq_C_mul,
      ←mul_assoc,←Polynomial.C_mul,pow_succ,Nat.cast_succ,add_assoc]

/-- The mixed Bernstein row basis at the two exponential rates. -/
def universalRow {k : ℕ} (i : Fin k) : ℂ[X] :=
  X^i.val*(X+Polynomial.C (1/2:ℂ))^(k-1-i.val)

def universalRowMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => (universalRow i).coeff j.val

theorem universalRow_degree {k : ℕ} (i : Fin k) :
    (universalRow i).natDegree < k := by
  unfold universalRow
  apply lt_of_le_of_lt Polynomial.natDegree_mul_le
  simp only [Polynomial.natDegree_X_pow,Polynomial.natDegree_pow_X_add_C]
  omega

theorem universalRowMatrix_det (k : ℕ) :
    (universalRowMatrix k).det=∏ i : Fin k,(1/2:ℂ)^(k-1-i.val) := by
  classical
  have htri : (universalRowMatrix k).IsUpperTriangular := by
    intro i j hij
    unfold universalRowMatrix universalRow
    simp only [Matrix.of_apply,Polynomial.coeff_X_pow_mul']
    have hh : j.val < i.val := hij
    rw [if_neg (not_le_of_gt hh)]
  rw [Matrix.det_of_isUpperTriangular htri]
  apply Finset.prod_congr rfl
  intro i hi
  simp [universalRowMatrix,universalRow,Polynomial.coeff_X_pow_mul',Polynomial.coeff_zero_eq_eval_zero]

theorem universalRowMatrix_ne_zero (k : ℕ) : (universalRowMatrix k).det≠0 := by
  rw [universalRowMatrix_det]
  exact Finset.prod_ne_zero_iff.mpr fun i _=>pow_ne_zero _ (by norm_num)

theorem universalRow_eval_left {k : ℕ} (i : Fin k) (d : ℤ) (a : ℂ) :
    operatorEval (-1/2) (universalRow i) (signedScaled (1/2) d a) =
      Polynomial.C ((-1/2:ℂ)^(k-1)) *
        signedScaled (1/2) (d-(k-1-i.val:ℕ)) (a+(k-1:ℕ)) := by
  simp only [universalRow,map_mul,map_pow,operatorEval_X,operatorEval_X_add_C]
  rw [show (-1/2:ℂ)+1/2=0 by ring,Module.End.mul_apply]
  rw [signedScaled_derivative_pow]
  rw [←Polynomial.smul_eq_C_mul,map_smul,
    show (-1/2:ℂ)=-(1/2:ℂ) by ring,signedScaled_pivot_pow,Polynomial.smul_eq_C_mul,
    ←mul_assoc,←Polynomial.C_mul,←pow_add]
  have hs : k-1-i.val+i.val=k-1 := Nat.sub_add_cancel (by omega)
  rw [hs,add_assoc,←Nat.cast_add,hs]
  rw [map_pow]

theorem universalRow_eval_right {k : ℕ} (i : Fin k) (d : ℤ) (a : ℂ) :
    operatorEval 0 (universalRow i) (signedScaled (-1/2) d a) =
      Polynomial.C ((1/2:ℂ)^(k-1)) *
        signedScaled (-1/2) (d-i.val) (a+(k-1:ℕ)) := by
  simp only [universalRow,map_mul,map_pow,operatorEval_X,operatorEval_X_add_C,zero_add]
  rw [Module.End.mul_apply]
  have hh := signedScaled_pivot_pow (-1/2:ℂ) d a (k-1-i.val)
  rw [show -(-1/2:ℂ)=1/2 by ring] at hh
  rw [hh,←Polynomial.smul_eq_C_mul,map_smul,signedScaled_derivative_pow,Polynomial.smul_eq_C_mul,
    ←mul_assoc,←Polynomial.C_mul,show -(-1/2:ℂ)=1/2 by ring,←pow_add]
  have hs : k-1-i.val+i.val=k-1 := Nat.sub_add_cancel (by omega)
  rw [hs,add_assoc,←Nat.cast_add,hs]
  rw [map_pow]

def universalTransformed (m n : ℕ) (a : ℂ) :
    Matrix (Fin (m+n)) (Fin (m+n)) ℂ[X] :=
  Matrix.of fun i j=>operatorEval (umemuraRate m n j) (universalRow i) (umemuraColumn m n a j)

theorem universalTransformed_eq_mul (m n : ℕ) (a : ℂ) :
    universalTransformed m n a =
       Polynomial.C.mapMatrix (universalRowMatrix (m+n))*umemuraMatrix m n a := by
  apply Matrix.ext
  intro i j
  simp only [universalTransformed,Matrix.of_apply,Matrix.mul_apply,RingHom.mapMatrix_apply,Matrix.map_apply]
  rw [operatorEval_apply_sum _ _ _ (m+n) (universalRow_degree i),←Fin.sum_univ_eq_sum_range]
  rfl

def universalCharacter (m n : ℕ) (a : ℂ) :
    Matrix (Fin (m+n)) (Fin (m+n)) ℂ[X] :=
  Matrix.of fun i j => if j.val<m then
    signedScaled (1/2) ((2*j.val+1:ℕ)-(m+n-1-i.val:ℕ):ℤ) a
    else signedScaled (-1/2) ((2*(j.val-m)+1:ℕ)-(i.val:ℕ):ℤ) a

def universalColumnFactor (m n : ℕ) (j : Fin (m+n)) : ℂ :=
  if j.val<m then (-1/2:ℂ)^(m+n-1) else (1/2:ℂ)^(m+n-1)

theorem universalTransformed_eq_character (m n : ℕ) (a : ℂ) :
    universalTransformed m n a =
      universalCharacter m n (a+(m+n-1:ℕ)) *
      diagonal (fun j=>Polynomial.C (universalColumnFactor m n j)) := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal]
  simp only [universalTransformed,universalCharacter,universalColumnFactor,Matrix.of_apply]
  by_cases hj : j.val<m
  · rw [if_pos hj,if_pos hj]
    simp only [umemuraColumn,umemuraRate,if_pos hj]
    rw [show (laguerre (2*j.val+1) a).comp (Polynomial.C (1/2:ℂ)*X) =
      signedScaled (1/2) (2*j.val+1:ℕ) a by unfold signedScaled; exact congrArg (fun p : ℂ[X]=>p.comp (Polynomial.C _*X)) (signedLaguerre_nat _ _).symm]
    rw [universalRow_eval_left,mul_comm]
  · rw [if_neg hj,if_neg hj]
    simp only [umemuraColumn,umemuraRate,if_neg hj]
    rw [show (laguerre (2*(j.val-m)+1) a).comp (Polynomial.C (-1/2:ℂ)*X) =
      signedScaled (-1/2) (2*(j.val-m)+1:ℕ) a by unfold signedScaled; exact congrArg (fun p : ℂ[X]=>p.comp (Polynomial.C _*X)) (signedLaguerre_nat _ _).symm]
    rw [universalRow_eval_right,mul_comm]

theorem universalCharacter_det_equiv (m n : ℕ) (a : ℂ) :
    Polynomial.C (universalRowMatrix (m+n)).det * (umemuraMatrix m n a).det =
      (universalCharacter m n (a+(m+n-1:ℕ))).det *
        Polynomial.C (∏ j,universalColumnFactor m n j) := by
  have h := congrArg Matrix.det (universalTransformed_eq_mul m n a)
  rw [universalTransformed_eq_character,Matrix.det_mul,Matrix.det_diagonal,
    ←map_prod,Matrix.det_mul,←RingHom.map_det] at h
  exact h.symm

end
end LaguerreDiscriminant
