module
public import RectangularBinet
@[expose] public section
namespace LaguerreDiscriminant
open Matrix Polynomial Finset
noncomputable section

abbrev BiPoly := (ℂ[X])[X]

/-- Column exponent list of length n, strictly increasing and bounded by d. -/
abbrev ExponentList (n d : ℕ) := {q : Fin n→Fin (d+1) // StrictMono q}

theorem strictMono_fin_le {n d : ℕ} (q : Fin n→Fin d) (hq : StrictMono q) (i : Fin n) :
    i.val≤(q i).val := by
  let f : ℕ→ℕ := fun k => if hk : k<n then (q ⟨k,hk⟩).val else 0
  have hinc : ∀ k,k+1<n → f k<f (k+1) := by
    intro k hk
    simp only [f,dif_pos hk,dif_pos (show k<n by omega)]
    exact hq (show (⟨k,by omega⟩:Fin n) < ⟨k+1,hk⟩ from Nat.lt_succ_self k)
  have hh := ordered_gap f n hinc 0 i.val (by simpa using i.isLt)
  have hfi : f i.val=(q i).val := by unfold f;rw [dif_pos i.isLt]
  rw [Nat.zero_add,hfi] at hh
  omega

/-- Derivative monomial minor: the Vandermonde factor and pure monomial
from equation (3.7), proved by clearing powers of X from the rows. -/
theorem derivative_monomial_minor {n d : ℕ} (q : Fin n→Fin d) (hq : StrictMono q) :
    (Matrix.of fun i k : Fin n => (Polynomial.derivative^[i.val]) ((X:BiPoly)^((q k).val))).det =
      Polynomial.C (Polynomial.C ((Matrix.vandermonde fun k : Fin n => ((q k).val:ℂ)).det))*
        (X:BiPoly)^(∑ k : Fin n,(q k).val-∑ i : Fin n,i.val) := by
  let A : Matrix (Fin n) (Fin n) BiPoly :=
    Matrix.of fun i k => (Polynomial.derivative^[i.val]) ((X:BiPoly)^((q k).val))
  let Cmat : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i k => ((q k).val.descFactorial i.val:ℂ)
  let C2 : ℂ→+* BiPoly := Polynomial.C.comp Polynomial.C
  let F := C2.mapMatrix Cmat
  let L : Matrix (Fin n) (Fin n) BiPoly := diagonal fun i => X^i.val
  let R : Matrix (Fin n) (Fin n) BiPoly := diagonal fun k => X^(q k).val
  have he : L*A=F*R := by
    apply Matrix.ext
    intro i k
    simp only [L,R,A,F,Cmat,C2,Matrix.diagonal_mul,Matrix.mul_diagonal,Matrix.of_apply,RingHom.mapMatrix_apply,
      Matrix.map_apply,RingHom.comp_apply,Polynomial.iterate_derivative_X_pow_eq_C_mul]
    by_cases h : i.val≤(q k).val
    · rw [mul_left_comm,←pow_add,show i.val+((q k).val-i.val)=(q k).val by omega]
      simp
    · rw [Nat.descFactorial_of_lt (by omega)]
      simp
  have hdet := congrArg Matrix.det he
  rw [Matrix.det_mul,Matrix.det_mul] at hdet
  have hL : L.det=(X:BiPoly)^(∑ i:Fin n,i.val) := by
    change (diagonal fun i : Fin n => (X:BiPoly)^i.val).det=_
    rw [Matrix.det_diagonal,Finset.prod_pow_eq_pow_sum]
  have hR : R.det=(X:BiPoly)^(∑ k:Fin n,(q k).val) := by
    change (diagonal fun k : Fin n => (X:BiPoly)^(q k).val).det=_
    rw [Matrix.det_diagonal,Finset.prod_pow_eq_pow_sum]
  have hF : F.det=C2 Cmat.det := by
    rw [RingHom.map_det]
  have hCmat : Cmat.det=(Matrix.vandermonde fun k : Fin n => ((q k).val:ℂ)).det :=
    falling_det_vandermonde fun k => (q k).val
  rw [hL,hR,hF,hCmat] at hdet
  have hsum : (∑ i:Fin n,i.val)≤∑ k:Fin n,(q k).val := by
    apply Finset.sum_le_sum
    intro i _
    exact strictMono_fin_le q hq i
  rw [show (∑ k:Fin n,(q k).val)=(∑ i:Fin n,i.val)+(∑ k:Fin n,(q k).val-∑ i:Fin n,i.val) by omega,
    pow_add,mul_left_comm] at hdet
  have hh := mul_left_cancel₀ (pow_ne_zero _ (X_ne_zero : (X:BiPoly)≠0)) hdet
  exact hh

def deformedLaguerre (d D j : ℕ) : BiPoly :=
    ∑ k∈range (d+1), Polynomial.C (deformationCoefficient D j k)*X^k

def deformedWronskian (m n j : ℕ) : BiPoly :=
    (Matrix.of fun i k : Fin n => (Polynomial.derivative^[i.val]) (deformedLaguerre (m+n) (m+k.val+1) j)).det

theorem iterate_derivative_sum {ι : Type*} (s : Finset ι) (f : ι→BiPoly) (k : ℕ) :
    (Polynomial.derivative^[k]) (∑ i∈s,f i)=∑ i∈s,(Polynomial.derivative^[k]) (f i) := by
  classical
  have hadd (p q : BiPoly) :
      (Polynomial.derivative^[k]) (p+q)=(Polynomial.derivative^[k]) p+(Polynomial.derivative^[k]) q := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply',ih,Polynomial.derivative_add,Function.iterate_succ_apply',Function.iterate_succ_apply']
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,hadd,ih]

/-- Cauchy-Binet expansion of the actual bivariate determinant. -/
theorem deformedWronskian_expansion (m n j : ℕ) :
    deformedWronskian m n j =
      ∑ q : ExponentList n (m+n),
        Polynomial.C (Polynomial.C ((Matrix.vandermonde fun k : Fin n => ((q.val k).val:ℂ)).det))*
        X^(∑ k : Fin n,(q.val k).val-∑ i : Fin n,i.val)*
        Polynomial.C ((Matrix.of fun i k : Fin n =>
          deformationCoefficient (m+k.val+1) j ((q.val i).val)).det) := by
  classical
  let A : Matrix (Fin n) (Fin (m+n+1)) BiPoly := Matrix.of fun i q =>
      (Polynomial.derivative^[i.val]) ((X:BiPoly)^q.val)
  let B : Matrix (Fin (m+n+1)) (Fin n) BiPoly := Matrix.of fun q k =>
      Polynomial.C (deformationCoefficient (m+k.val+1) j q.val)
  have hM : (Matrix.of fun i k : Fin n => (Polynomial.derivative^[i.val]) (deformedLaguerre (m+n) (m+k.val+1) j))=A*B := by
    apply Matrix.ext
    intro i k
    simp only [Matrix.of_apply,Matrix.mul_apply,A,B,deformedLaguerre]
    rw [iterate_derivative_sum]
    simp only [Polynomial.iterate_derivative_C_mul]
    rw [Fin.sum_univ_eq_sum_range (fun q : ℕ => (Polynomial.derivative^[i.val]) ((X:BiPoly)^q) * Polynomial.C (deformationCoefficient (m+k.val+1) j q)) (m+n+1)]
    apply Finset.sum_congr rfl
    intro a _
    ring
  unfold deformedWronskian
  rw [hM,rectangular_cauchy_binet]
  apply Finset.sum_congr rfl
  intro q _
  have hA : A.submatrix id q.val = Matrix.of fun i k : Fin n =>
      (Polynomial.derivative^[i.val]) ((X:BiPoly)^((q.val k).val)) := rfl
  rw [hA,derivative_monomial_minor q.val q.property]
  have hB : B.submatrix q.val id = Polynomial.C.mapMatrix (Matrix.of fun i k : Fin n =>
          deformationCoefficient (m+k.val+1) j ((q.val i).val)) := rfl
  rw [hB,← RingHom.map_det]

end
end LaguerreDiscriminant
