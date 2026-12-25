module
public import LaguerreResultantScale
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

/-- Polynomial lift of the regularized Hermite scaling to both variables. -/
def scaledHermiteBi : ℕ→BiPoly
  | 0 => 1
  | 1 => X-Polynomial.C (X:ℂ[X])
  | n+2 => (X-Polynomial.C (Polynomial.C (2*(n+1:ℂ)+1)*(X:ℂ[X])))*scaledHermiteBi (n+1)-
      Polynomial.C (Polynomial.C (n+1:ℂ)*(1+Polynomial.C (n+1:ℂ)*(X:ℂ[X])^2))*scaledHermiteBi n

theorem scaledHermiteBi_specialize (ε : ℂ) (n : ℕ) :
    (scaledHermiteBi n).map (Polynomial.evalRingHom ε)=scaledHermite ε n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [scaledHermiteBi,scaledHermite]
  | one => simp [scaledHermiteBi,scaledHermite]
  | more n ih ih' =>
    simp [scaledHermiteBi,scaledHermite,ih,ih']

def scaledWronskianBi (m n : ℕ) : BiPoly :=
  (Matrix.of fun i j : Fin n => (Polynomial.derivative^[i.val]) (scaledHermiteBi (m+j.val+1))).det

theorem scaledWronskianBi_specialize (m n : ℕ) (ε : ℂ) :
    (scaledWronskianBi m n).map (Polynomial.evalRingHom ε)=scaledWronskian m n ε := by
  let f : BiPoly→+* ℂ[X] := Polynomial.mapRingHom (Polynomial.evalRingHom ε)
  change f (scaledWronskianBi m n)=_
  unfold scaledWronskianBi scaledWronskian wronskianMatrix
  rw [RingHom.map_det]
  congr 1
  apply Matrix.ext
  intro i j
  change ((Polynomial.derivative^[i.val]) (scaledHermiteBi (m+j.val+1))).map (Polynomial.evalRingHom ε)=_
  rw [←Polynomial.iterate_derivative_map,scaledHermiteBi_specialize]
  rfl

/-- The resultant of the actual Laguerre family and its z derivative, as
a polynomial in α=μ+n. The fixed size is the exact degree in z. -/
def laguerreResultantBi (m n : ℕ) : ℂ[X] :=
  (deformedWronskian m n 0).resultant (deformedWronskian m n 0).derivative
    (n*(m+1)) (n*(m+1)-1)

def scaledResultantBi (m n : ℕ) : ℂ[X] :=
  (scaledWronskianBi m n).resultant (scaledWronskianBi m n).derivative
    (n*(m+1)) (n*(m+1)-1)

theorem laguerreResultantBi_eval (m n : ℕ) (α : ℂ) :
    (laguerreResultantBi m n).eval α=derivativeResultant (laguerreT m n (α-n)) := by
  unfold laguerreResultantBi
  change (Polynomial.evalRingHom α) _=_
  rw [←Polynomial.resultant_map_map,←Polynomial.derivative_map,deformedWronskian_specialize_T]
  unfold derivativeResultant
  rw [laguerreT_degree]
  rw [show α-(0:ℕ)-n=α-n by norm_num]

theorem scaledResultantBi_eval (m n : ℕ) {ε : ℂ} (he : ε≠0) :
    (scaledResultantBi m n).eval ε=derivativeResultant (scaledWronskian m n ε) := by
  unfold scaledResultantBi
  change (Polynomial.evalRingHom ε) _=_
  rw [←Polynomial.resultant_map_map,←Polynomial.derivative_map,scaledWronskianBi_specialize]
  unfold derivativeResultant
  rw [scaledWronskian_degree m n he]

theorem scaledResultantBi_identity (m n : ℕ) {ε : ℂ} (he : ε≠0) :
    (scaledResultantBi m n).eval ε =
      (monicColumnFactor m n)^(n*(m+1)+(n*(m+1)-1))*
      ε^((n*(m+1))*(n*(m+1)-1))*(laguerreResultantBi m n).eval ((ε⁻¹)^2) := by
  rw [scaledResultantBi_eval m n he,scaledWronskian_resultant m n he,laguerreResultantBi_eval]

end
end LaguerreDiscriminant
