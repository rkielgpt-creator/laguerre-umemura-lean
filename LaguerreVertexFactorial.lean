module
public import LaguerreExplicitPrefactor
public import LaguerreVertexSigns
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

def minorMagnitude (m n j:ℕ) (q:Fin n→ℕ) : ℂ :=
    (∏ i : Fin n,((m+i.val+1-j).factorial:ℂ)) *
    (∏ i : Fin n,((m+i.val+1).factorial:ℂ)⁻¹) *
    (pascalMinor m n q).det *
    (∏ i : Fin n,if q i<j then ((j-q i-1).factorial:ℂ) else 1) *
    (∏ i : Fin n,((q i-j).factorial:ℂ))⁻¹

theorem coefficient_minor_exact (m n j : ℕ) (hj : j ≤ m+1) (q : Fin n→ℕ)
    (hq : StrictMono q) (hmax : ∀ k,q k ≤ m+n) :
    (Matrix.of fun i k : Fin n=>deformationCoefficient (m+i.val+1) j (q k)).det.trailingCoeff =
      (-1:ℂ)^(minorSignExponent j q)*minorMagnitude m n j q := by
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
  change M.det.trailingCoeff=(-1:ℂ)^(minorSignExponent j q)*minorMagnitude m n j q
  apply mul_right_cancel₀ hW.ne_zero
  change M.det.trailingCoeff * _ = ((-1:ℂ)^(minorSignExponent j q)*pos) * _
  unfold minorSignExponent pos
  rw [pow_add]
  rw [htr]
  field_simp [hW.ne_zero]

def vertexFactorialFormula (m n j r:ℕ) : ℂ :=
    let q : Fin n→ℕ := fun i=>minExponent j r i.val
    (-1:ℂ)^(vertexSignExponent j n r) *
      ((Matrix.vandermonde fun i:Fin n=>(q i:ℂ)).det)^2 *
      (∏ i:Fin n,((m+i.val+1-j).factorial:ℂ)) *
      (∏ i:Fin n,((q i).factorial*((m+n-q i).factorial):ℂ)⁻¹) *
      (∏ i:Fin n,if q i<j then ((j-q i-1).factorial:ℂ) else 1) *
      (∏ i:Fin n,((q i-j).factorial:ℂ))⁻¹

theorem vertexCoeff_factorial {m n j r:ℕ} (hj:j≤m+1) (hrn:r≤n) (hrj:r≤j) :
    ((deformedWronskian m n j).coeff (vertexExponent j n r)).coeff r =
      vertexFactorialFormula m n j r := by
  let q0 := minimalList hrn hrj hj
  let q : Fin n→ℕ := fun i=>(q0.val i).val
  have hq : StrictMono q := fun a b h=>q0.property h
  have hmax : ∀ i,q i≤m+n := fun i=>Nat.le_of_lt_succ (q0.val i).isLt
  have htran : minorCoefficient j q0 =
    (Matrix.of fun i k : Fin n => deformationCoefficient (m+i.val+1) j (q k)).det := by
    unfold minorCoefficient
    rw [←Matrix.det_transpose]
    rfl
  have hord := (minorCoefficient_order q0 hj).2
  rw [minimalList_count hrn hrj hj,Polynomial.rootMultiplicity_eq_natTrailingDegree'] at hord
  have hcoef : (minorCoefficient j q0).coeff r=(minorCoefficient j q0).trailingCoeff := by
    unfold Polynomial.trailingCoeff
    rw [hord]
  rw [vertexCoeff_unique_term hj hrn hrj,hcoef,htran,coefficient_minor_exact m n j hj q hq hmax,signExponent_minimalList hj hrn hrj]
  unfold minorMagnitude
  rw [pascalMinor_det_formula m n q hmax]
  have hv : vandermondeCoefficient q0=(Matrix.vandermonde fun i:Fin n=>(q i:ℂ)).det := rfl
  rw [hv]
  unfold vertexFactorialFormula
  change _ = (-1:ℂ)^(vertexSignExponent j n r) *
      ((Matrix.vandermonde fun i:Fin n=>(q i:ℂ)).det)^2 *
      (∏ i:Fin n,((m+i.val+1-j).factorial:ℂ)) *
      (∏ i:Fin n,((q i).factorial*((m+n-q i).factorial):ℂ)⁻¹) *
      (∏ i:Fin n,if q i<j then ((j-q i-1).factorial:ℂ) else 1) *
      (∏ i:Fin n,((q i-j).factorial:ℂ))⁻¹
  have hn : (∏ i:Fin n,((m+i.val+1).factorial:ℂ))≠0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _=>by exact_mod_cast Nat.factorial_ne_zero _)
  rw [Finset.prod_inv_distrib]
  set u := ∏ i:Fin n,((m+i.val+1).factorial:ℂ) 
  field_simp [hn]

def factorialRatios (m n:ℕ) (k:Fin (min (m+1) n)) : ℂ :=
    -(vertexFactorialFormula m n (m+1) (k.val+1))/(vertexFactorialFormula m n (m+1) k.val)

theorem coalescentRatios_factorial (m n:ℕ) :
    coalescentRatios m n = factorialRatios m n := by
  funext k
  unfold coalescentRatios factorialRatios edgePrevCoeff edgeNextCoeff
  rw [vertexCoeff_factorial (by omega) (by have := k.isLt;omega) (by have := k.isLt;omega),
    vertexCoeff_factorial (by omega) (by have := k.isLt;omega) (by have := k.isLt;omega)]

/-- Exact all-index factorial and Vandermonde-product prefactor, obtained
by evaluating the all-coalescent Newton branches rather than assuming a
generalized Hermite discriminant theorem. -/
theorem laguerre_factorial_prefactor (m n:ℕ) (hn:0<n) :
    (laguerreResultantBi m n).leadingCoeff =
      (laguerreT m n 0).leadingCoeff^(n*(m+1)+(n*(m+1)-1)) *
        fullGroupProduct (fun k:Fin (min (m+1) n)=>edgeWidth (m+1) n (k.val+1)) (factorialRatios m n) /
        otherExceptionalProduct m n (-(m+1:ℂ)) := by
  rw [←coalescentRatios_factorial]
  exact laguerre_exact_prefactor m n hn

end
end LaguerreDiscriminant
