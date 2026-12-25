module
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Polynomial.Roots
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

def borderMinor {R : Type*} {k : ℕ} (A : Matrix (Fin k) (Fin k) R)
    (B : Matrix (Fin k) (Fin 2) R) (C : Matrix (Fin 2) (Fin k) R)
    (D : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    Matrix (Fin k⊕Fin 1) (Fin k⊕Fin 1) R :=
  Matrix.fromBlocks A (Matrix.of fun r _=>B r j) (Matrix.of fun _ c=>C i c) (Matrix.of fun _ _=>D i j)

/-- The Desnanot-Jacobi identity with an invertible central block. -/
theorem jacobiBorder_invertible {R : Type*} [CommRing R] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) R) [Invertible A] (B : Matrix (Fin k) (Fin 2) R)
    (C : Matrix (Fin 2) (Fin k) R) (D : Matrix (Fin 2) (Fin 2) R) :
    (Matrix.fromBlocks A B C D).det*A.det =
      (borderMinor A B C D 0 0).det*(borderMinor A B C D 1 1).det -
      (borderMinor A B C D 0 1).det*(borderMinor A B C D 1 0).det := by
  have hm (i j : Fin 2) :
      (borderMinor A B C D i j).det=A.det*(D-C*⅟A*B) i j := by
    rw [borderMinor,Matrix.det_fromBlocks₁₁,Matrix.det_fin_one]
    simp [Matrix.mul_apply]
  rw [Matrix.det_fromBlocks₁₁,Matrix.det_fin_two,hm,hm,hm,hm]
  ring

theorem map_borderMinor {R S : Type*} [CommRing R] [CommRing S] {k : ℕ}
    (f : R→+* S) (A : Matrix (Fin k) (Fin k) R)
    (B : Matrix (Fin k) (Fin 2) R) (C : Matrix (Fin 2) (Fin k) R)
    (D : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    f.mapMatrix (borderMinor A B C D i j) =
      borderMinor (f.mapMatrix A) (B.map f) (C.map f) (f.mapMatrix D) i j := by
  ext r c
  rcases r with r|r <;> rcases c with c|c <;> rfl

theorem map_borderFull {R S : Type*} [CommRing R] [CommRing S] {k : ℕ}
    (f : R→+* S) (A : Matrix (Fin k) (Fin k) R)
    (B : Matrix (Fin k) (Fin 2) R) (C : Matrix (Fin 2) (Fin k) R)
    (D : Matrix (Fin 2) (Fin 2) R) :
    f.mapMatrix (Matrix.fromBlocks A B C D) =
      Matrix.fromBlocks (f.mapMatrix A) (B.map f) (C.map f) (f.mapMatrix D) := by
  ext r c
  rcases r with r|r <;> rcases c with c|c <;> rfl

/-- Remove the central-invertibility premise by a polynomial perturbation.
The leading term of the perturbed central determinant is monic, so the
identity holds at every point by polynomial equality. -/
theorem jacobiBorder {K : Type*} [Field K] [CharZero K] {k : ℕ} (A : Matrix (Fin k) (Fin k) K)
    (B : Matrix (Fin k) (Fin 2) K) (C : Matrix (Fin 2) (Fin k) K)
    (D : Matrix (Fin 2) (Fin 2) K) :
    (Matrix.fromBlocks A B C D).det*A.det =
      (borderMinor A B C D 0 0).det*(borderMinor A B C D 1 1).det -
      (borderMinor A B C D 0 1).det*(borderMinor A B C D 1 0).det := by
  let Ap:=(-A).charmatrix
  let Bp:=B.map Polynomial.C
  let Cp:=C.map Polynomial.C
  let Dp:=Polynomial.C.mapMatrix D
  let p:K[X] := (Matrix.fromBlocks Ap Bp Cp Dp).det*Ap.det
  let q:K[X] := (borderMinor Ap Bp Cp Dp 0 0).det*(borderMinor Ap Bp Cp Dp 1 1).det -
    (borderMinor Ap Bp Cp Dp 0 1).det*(borderMinor Ap Bp Cp Dp 1 0).det
  have hn : Ap.det≠0 := (-A).charpoly_monic.ne_zero
  letI : Infinite K := Infinite.of_injective (fun x : ℕ => (x:K)) Nat.cast_injective
  have hset : Set.Infinite {x : K | Ap.det.eval x ≠ 0} := by
    simpa only [Set.compl_setOf,Polynomial.IsRoot] using
      (Polynomial.finite_setOfPred_isRoot hn).infinite_compl
  have hpoly : p=q := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply hset.mono
    intro x hx
    let f:=Polynomial.evalRingHom x
    have ha : (f.mapMatrix Ap).det≠0 := by
      rw [←RingHom.map_det]
      exact hx
    letI : Invertible (f.mapMatrix Ap).det := invertibleOfNonzero ha
    letI : Invertible (f.mapMatrix Ap) := Matrix.invertibleOfDetInvertible _
    have hj:=jacobiBorder_invertible (f.mapMatrix Ap) (Bp.map f) (Cp.map f) (f.mapMatrix Dp)
    simp only [←map_borderMinor,←map_borderFull,←RingHom.map_det] at hj
    simpa [p,q,f] using hj
  have h0 := congrArg (fun r : K[X]=>r.eval 0) hpoly
  let f:=Polynomial.evalRingHom (0:K)
  have ha : f.mapMatrix Ap=A := by
    ext i j
    simp [Ap,f,Matrix.charmatrix,Matrix.diagonal_apply]
    split_ifs <;> simp
  have hb : Bp.map f=B := by ext i j; simp [Bp,f]
  have hc : Cp.map f=C := by ext i j; simp [Cp,f]
  have hd : f.mapMatrix Dp=D := by ext i j; simp [Dp,f]
  change f p=f q at h0
  simp only [p,q,map_mul,map_sub,RingHom.map_det,map_borderFull,map_borderMinor,ha,hb,hc,hd] at h0
  exact h0

end
end LaguerreDiscriminant
