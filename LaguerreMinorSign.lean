module
public import LaguerrePascalSign
public import Mathlib.Algebra.Polynomial.Reverse
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

theorem trailingCoeff_const (a : ℂ) : (Polynomial.C a).trailingCoeff=a := by
  by_cases h : a=0
  · simp [h]
  · rw [Polynomial.trailingCoeff_eq_coeff_zero (by simp [h]),Polynomial.coeff_C_zero]

theorem trailingCoeff_one_complex : (1:ℂ[X]).trailingCoeff=1 := by
  simpa using trailingCoeff_const 1

theorem trailingCoeff_X_complex : (X:ℂ[X]).trailingCoeff=1 := by
  simp [Polynomial.trailingCoeff]

theorem trailingCoeff_prod {ι : Type*} (s : Finset ι) (p : ι→ℂ[X]) :
    (∏ i∈s,p i).trailingCoeff=∏ i∈s,(p i).trailingCoeff := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [trailingCoeff_one_complex]
  | @insert i s hi ih => rw [prod_insert hi,Polynomial.trailingCoeff_mul,ih,prod_insert hi]

theorem trailingCoeff_of_eval_ne_zero (p : ℂ[X]) (h : p.eval 0≠0) :
    p.trailingCoeff=p.eval 0 := by
  rw [←Polynomial.coeff_zero_eq_eval_zero] at h ⊢
  exact Polynomial.trailingCoeff_eq_coeff_zero h

theorem positiveFactor_trailing (D j : ℕ) :
    (positiveFactor D j).trailingCoeff=((D-j).factorial:ℂ) := by
  rw [trailingCoeff_of_eval_ne_zero,positiveFactor_eval_zero]
  · exact positiveFactor_nonroot D j

theorem negativeFactor_trailing (j q : ℕ) :
    (negativeFactor j q).trailingCoeff=
      if q<j then (-1:ℂ)^(j-q-1)*((j-q-1).factorial:ℂ) else 1 := by
  by_cases h : q<j
  · rw [if_pos h,negativeFactor_split h,Polynomial.trailingCoeff_mul]
    have hn := negativeFactor_regular_nonroot (j-q-1)
    rw [trailingCoeff_of_eval_ne_zero _ hn]
    simp only [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,zero_add]
    rw [ascPochhammer_eval_neg_eq_descPochhammer,descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_self]
    rw [trailingCoeff_X_complex,mul_one]
  · simp [trailingCoeff_one_complex,negativeFactor,Nat.sub_eq_zero_of_le (by omega : j ≤ q),ascPochhammer_zero,h]

theorem entryScalar_det_formula (m n : ℕ) (q : Fin n→ℕ) :
    (Matrix.of fun i k : Fin n=>entryScalar (m+i.val+1) (q k)).det =
      (∏ i : Fin n,((m+i.val+1).factorial:ℂ)⁻¹)*
      (pascalMinor m n q).det * (-1:ℂ)^(∑ i : Fin n,q i) := by
  have he : (Matrix.of fun i k : Fin n=>entryScalar (m+i.val+1) (q k)) =
      diagonal (fun i : Fin n => ((m+i.val+1).factorial:ℂ)⁻¹)*pascalMinor m n q*
      diagonal (fun k : Fin n => (-1:ℂ)^(q k)) := by
    apply Matrix.ext
    intro i k
    simp [Matrix.mul_diagonal,Matrix.diagonal_mul,pascalMinor,entryScalar_choose]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal,
    Finset.prod_pow_eq_pow_sum]

def minorSignExponent {n : ℕ} (j : ℕ) (q : Fin n→ℕ) : ℕ :=
    (∑ i : Fin n, q i)+(∑ i : Fin n, if q i<j then j-q i-1 else 0)

theorem coefficient_minor_sign (m n j : ℕ) (hj : j ≤ m+1) (q : Fin n→ℕ)
    (hq : StrictMono q) (hmax : ∀ k,q k ≤ m+n) :
    ∃ z : ℂ, CPositive z ∧
    (Matrix.of fun i k : Fin n=>deformationCoefficient (m+i.val+1) j (q k)).det.trailingCoeff =
      (-1:ℂ)^(minorSignExponent j q)*z := by
  let M : Matrix (Fin n) (Fin n) ℂ[X] := Matrix.of fun i k => deformationCoefficient (m+i.val+1) j (q k)
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i k => entryScalar (m+i.val+1) (q k)
  let B := Polynomial.C.mapMatrix A
  let L : Fin n→ℂ[X] := fun i => positiveFactor (m+i.val+1) j
  let R : Fin n→ℂ[X] := fun k => negativeFactor j (q k)
  let W : Fin n→ℂ[X] := fun k => positiveFactor (q k) j
  have hM : M*diagonal W=diagonal L*B*diagonal R := by
    apply Matrix.ext
    intro i k
    simp only [M,L,R,W,B,A,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
    rw [coefficient_factorization _ _ _ (by omega : j ≤ m+i.val+1)]
    ring
  have hd := congrArg Matrix.det hM
  simp only [Matrix.det_mul,Matrix.det_diagonal] at hd
  have hB : B.det=Polynomial.C A.det := by rw [RingHom.map_det]
  rw [hB] at hd
  have htr := congrArg Polynomial.trailingCoeff hd
  simp only [Polynomial.trailingCoeff_mul,trailingCoeff_prod,trailingCoeff_const] at htr
  simp only [L,R,W,positiveFactor_trailing,negativeFactor_trailing] at htr
  have hA := entryScalar_det_formula m n q
  change A.det = _ at hA
  rw [hA] at htr
  let negAbs : Fin n→ℂ := fun k => if q k<j then ((j-q k-1).factorial:ℂ) else 1
  have hprod : (∏ i : Fin n, if q i<j then (-1:ℂ)^(j-q i-1)*((j-q i-1).factorial:ℂ) else 1) =
    (-1:ℂ)^(∑ i : Fin n,if q i<j then j-q i-1 else 0)*(∏ i,negAbs i) := by
    rw [←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    by_cases h : q i<j <;> simp [negAbs,h]
  rw [hprod] at htr
  let pos : ℂ := (∏ i : Fin n,((m+i.val+1-j).factorial:ℂ))*
    (∏ i : Fin n,((m+i.val+1).factorial:ℂ)⁻¹)*
    (pascalMinor m n q).det*(∏ i,negAbs i)*
      (∏ i : Fin n,((q i-j).factorial:ℂ))⁻¹
  have hW : CPositive (∏ i : Fin n,((q i-j).factorial:ℂ)) := by
    apply CPositive.prod
    intro i hi
    exact CPositive_nat (Nat.factorial_pos _)
  have hpos : CPositive pos := by
    dsimp [pos]
    apply CPositive.mul
    · apply CPositive.mul
      · apply CPositive.mul
        · apply CPositive.mul
          · apply CPositive.prod
            intro i hi
            exact CPositive_nat (Nat.factorial_pos _)
          · apply CPositive.prod
            intro i hi
            exact (CPositive_nat (Nat.factorial_pos _)).inv
        · exact pascalMinor_det_pos m n q hq hmax
      · apply CPositive.prod
        intro i hi
        by_cases h : q i<j
        · simpa [negAbs,h] using CPositive_nat (Nat.factorial_pos (j-q i-1))
        · simpa [negAbs,h] using CPositive_one
    · exact hW.inv
  refine ⟨pos,hpos,?_⟩
  change M.det.trailingCoeff=(-1:ℂ)^(minorSignExponent j q)*pos
  apply mul_right_cancel₀ hW.ne_zero
  unfold minorSignExponent pos
  rw [pow_add]
  rw [htr]
  field_simp [hW.ne_zero]

end
end LaguerreDiscriminant
