module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Complex.Basic
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Tactic
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

namespace LaguerrePaperSpec
open Polynomial Matrix Finset Filter Asymptotics
open scoped Topology
noncomputable section

def genBinom (a : ℂ) (r : ℕ) : ℂ := (∏ i∈range r, (a-i))/(r.factorial:ℂ)

def laguerre (D : ℕ) (α : ℂ) : ℂ[X] :=
    ∑ q∈range (D+1), monomial q ((-1:ℂ)^q/(q.factorial:ℂ)*genBinom (α+D) (D-q))

def rectangularWronskian (m n : ℕ) (α : ℂ) : ℂ[X] :=
  Matrix.det (fun i j : Fin n => (Polynomial.derivative^[i.val]) (laguerre (m+j.val+1) α))

def wronskianMatrix {n : ℕ} (p : Fin n→ℂ[X]) : Matrix (Fin n) (Fin n) ℂ[X] :=
    Matrix.of fun i j => (Polynomial.derivative^[i.val]) (p j)

def laguerreT (m n : ℕ) (μ : ℂ) : ℂ[X] :=
    Matrix.det (Matrix.of fun i j : Fin n => (Polynomial.derivative^[i.val+j.val])
      (laguerre (m+n) (μ+1)))

def exponent (a p : ℚ) : ℚ := a*p^2-p*(p-1)*(p-2)/3

def publishedF (a p:ℚ) : ℕ := (⌊exponent a p⌋).toNat

def radix (i:ℕ):ℝ := (i+1:ℕ)

abbrev BiPoly := (ℂ[X])[X]

def deformationCoefficient (D j q : ℕ) : ℂ[X] :=
  if q≤D then Polynomial.C ((-1:ℂ)^q/((q.factorial:ℂ)*((D-q).factorial:ℂ))) *
    (ascPochhammer ℂ (D-q)).comp (X+Polynomial.C ((q:ℂ)-j+1))
  else 0

def deformedLaguerre (d D j : ℕ) : BiPoly :=
    ∑ k∈range (d+1), Polynomial.C (deformationCoefficient D j k)*X^k

def deformedWronskian (m n j : ℕ) : BiPoly :=
    (Matrix.of fun i k : Fin n => (Polynomial.derivative^[i.val]) (deformedLaguerre (m+n) (m+k.val+1) j)).det

def vertexExponent (j n r : ℕ) := (j-r)*(n-r)

def edgeWeight (j n k : ℕ) : ℤ := (j:ℤ)+n+1-2*k

def edgeWidth (j n k : ℕ) : ℕ := j+n+1-2*k

def edgePrevCoeff (m n j J N : ℕ) (k : Fin (min J N)) : ℂ :=
  ((deformedWronskian m n j).coeff (vertexExponent J N k.val)).coeff k.val

def edgeNextCoeff (m n j J N : ℕ) (k : Fin (min J N)) : ℂ :=
  ((deformedWronskian m n j).coeff (vertexExponent J N (k.val+1))).coeff (k.val+1)

def nonzeroRootFinset (p:ℂ[X]) : Finset ℂ :=
    (p.roots.filter (fun z=>z≠0)).toFinset

def actualAllBranches (m n j J N:ℕ) : Prop :=
    ∃ (S : Fin (min J N)→Finset ℂ) (L:ℕ)
      (v : (Σ k,(S k:Type))→ℂ→ℂ)
      (u : nonzeroRootFinset (laguerreT m n (-(j:ℂ)-n))→ℂ→ℂ),
      0<L ∧ (∀ k,(S k).card=edgeWidth J N (k.val+1)) ∧
      (∀ k : Fin (min J N), edgeWidth J N (k.val+1)∣L) ∧
      (∀ i : (Σ k,(S k:Type)), v i 0=i.2 ∧ ContinuousAt (v i) 0 ∧
        (i.2:ℂ)≠0 ∧ edgePrevCoeff m n j J N i.1*(i.2:ℂ)^(edgeWidth J N (i.1.val+1))+
          edgeNextCoeff m n j J N i.1=0) ∧
      (∀ z, u z 0=z ∧ DifferentiableAt ℂ (u z) 0) ∧
      (∀ᶠ t in 𝓝[≠] (0:ℂ),
        let F := laguerreT m n (t^L-j-n)
        let w : (Σ k,(S k:Type)) ⊕ nonzeroRootFinset (laguerreT m n (-(j:ℂ)-n)) → ℂ :=
          Sum.elim (fun i=>t^(L/edgeWidth J N (i.1.val+1))*v i t) (fun z=>u z t)
        (∀ i,F.IsRoot (w i)) ∧ Function.Injective w ∧
        (∀ x:ℂ,F.IsRoot x→∃ i,x=w i))

def completeOriginGroups (m n j J N:ℕ) : Prop :=
    ∃ (S : Fin (min J N)→Finset ℂ) (L:ℕ) (v : (Σ k,(S k:Type))→ℂ→ℂ) (r:ℝ),
      0<L ∧ 0<r ∧ (∀ k, (S k).card=edgeWidth J N (k.val+1)) ∧
      (∀ k : Fin (min J N), edgeWidth J N (k.val+1)∣L) ∧
      Fintype.card (Σ k,(S k:Type))=J*N ∧
      (∀ i : (Σ k,(S k:Type)), v i 0=i.2 ∧ ContinuousAt (v i) 0 ∧
        (i.2:ℂ)≠0 ∧ edgePrevCoeff m n j J N i.1*(i.2:ℂ)^(edgeWidth J N (i.1.val+1))+
          edgeNextCoeff m n j J N i.1=0) ∧
      (∀ᶠ t in 𝓝[≠] (0:ℂ),
        (∀ i : (Σ k,(S k:Type)),
          ‖t^(L/edgeWidth J N (i.1.val+1))*v i t‖<r ∧
          (laguerreT m n (t^L-j-n)).eval
            (t^(L/edgeWidth J N (i.1.val+1))*v i t)=0) ∧
        Function.Injective (fun i : (Σ k,(S k:Type)) => t^(L/edgeWidth J N (i.1.val+1))*v i t) ∧
        (∀ x:ℂ, ‖x‖<r → (laguerreT m n (t^L-j-n)).eval x=0 →
          ∃ i : (Σ k,(S k:Type)), x=t^(L/edgeWidth J N (i.1.val+1))*v i t))

/-- Theorem 1.2 in one joint assertion: every normalized h-th-root
label, explicit radial constants, common uniform error, all actual
roots distinct and exhausted, and the nonzero remainder. -/
def actualDirectionalJoin (m n j J N:ℕ) (kSign:Fin (min J N)→ℕ) (σ:ℂ) : Prop :=
  ∃ (S:Fin (min J N)→Finset ℂ) (ρ:Fin (min J N)→ℝ) (C r:ℝ)
    (z:(Σ k,(S k:Type))→ℝ→ℂ)
    (u:nonzeroRootFinset (laguerreT m n (-(j:ℂ)-n))→ℝ→ℂ),
    0<C ∧ 0<r ∧
    (∀ k:Fin (min J N),
      (S k).card=edgeWidth J N (k.val+1) ∧
      (∀ w:ℂ,w∈S k ↔ w^(edgeWidth J N (k.val+1))=σ*(-1:ℂ)^(kSign k)) ∧
      0<ρ k ∧
      -(edgeNextCoeff m n j J N k/edgePrevCoeff m n j J N k)=
        (-1:ℂ)^(kSign k)*((ρ k:ℝ):ℂ)^(edgeWidth J N (k.val+1)) ∧
      ρ k=‖edgeNextCoeff m n j J N k/edgePrevCoeff m n j J N k‖^
        (1/(edgeWidth J N (k.val+1):ℝ))) ∧
    Fintype.card (Σ k,(S k:Type))=J*N ∧
    Fintype.card ((Σ k,(S k:Type)) ⊕ nonzeroRootFinset (laguerreT m n (-(j:ℂ)-n)))=n*(m+1) ∧
    (∀ i,Tendsto (z i) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ))) ∧
    (∀ a,Tendsto (u a) (𝓝[>] (0:ℝ)) (𝓝 (a:ℂ))) ∧
    (∀ᶠ (ε:ℝ) in 𝓝[>] (0:ℝ),
      let F:=laguerreT m n (σ*(ε:ℂ)-j-n)
      let w:(Σ k,(S k:Type)) ⊕ nonzeroRootFinset (laguerreT m n (-(j:ℂ)-n))→ℂ:=
        Sum.elim (fun i=>z i ε) (fun a=>u a ε)
      (∀ i,‖z i ε‖<r ∧
        ‖z i ε-((ρ i.1:ℝ):ℂ)*((ε^(1/(edgeWidth J N (i.1.val+1):ℝ)):ℝ):ℂ)*i.2‖
          ≤ C*ε^(2/(edgeWidth J N (i.1.val+1):ℝ))) ∧
      (∀ a,r<‖u a ε‖) ∧
      (∀ i,F.IsRoot (w i)) ∧ Function.Injective w ∧ F.roots.Nodup ∧
      (∀ x:ℂ,F.IsRoot x→∃ i,x=w i) ∧
      (∀ x:ℂ,‖x‖<r→F.IsRoot x→∃ i,x=z i ε))

def probabilistsHermite : ℕ→ℂ[X]
  | 0 => 1
  | 1 => X
  | n+2 => X*probabilistsHermite (n+1)-Polynomial.C (n+1:ℂ)*probabilistsHermite n

def rectBetaSequence (M n k:ℕ) (i:Fin (n+(n+k))) : ℕ :=
    if i.val<n+k then 2*i.val+1 else 2*(M+(i.val-(n+k)))

def directBetaDegrees {k n:ℕ} (E:Fin k ⊕ Fin n ≃ Fin (k+n)) (i:Fin n) : ℕ := (E (Sum.inr i)).val

def dualBetaDegrees {k n:ℕ} (E:Fin k ⊕ Fin n ≃ Fin (k+n)) (i:Fin k) : ℕ := k+n-1-(E (Sum.inl i)).val

def hermiteDegreeWronskian {n:ℕ} (d:Fin n→ℕ) : ℂ[X] :=
    (wronskianMatrix fun j=>probabilistsHermite (d j)).det

def expDerivative (c : ℂ) (p : ℂ[X]) : ℂ[X] :=
  p.derivative + Polynomial.C c * p

def umemuraColumn (m n : ℕ) (κ : ℂ) (j : Fin (m+n)) : ℂ[X] :=
  if j.val < m then
    (laguerre (2*j.val+1) κ).comp (Polynomial.C (1/2:ℂ)*X)
  else
    (laguerre (2*(j.val-m)+1) κ).comp (Polynomial.C (-1/2:ℂ)*X)

def umemuraRate (m n : ℕ) (j : Fin (m+n)) : ℂ :=
  if j.val < m then -1/2 else 0

def umemuraMatrix (m n : ℕ) (κ : ℂ) : Matrix (Fin (m+n)) (Fin (m+n)) ℂ[X] :=
  Matrix.of fun i j => (expDerivative (umemuraRate m n j))^[i.val] (umemuraColumn m n κ j)

def umemuraNormalization (m n : ℕ) : ℂ :=
  (-1:ℂ)^m * 2^((m+n)*(m+n+1)/2) *
    (∏ j ∈ Finset.Ico 1 m, ((2*j+1).factorial:ℂ)/(j.factorial:ℂ)) *
    (∏ j ∈ Finset.Ico 1 n, ((2*j+1).factorial:ℂ)/(j.factorial:ℂ))

def umemura (m n : ℕ) (κ : ℂ) : ℂ[X] :=
  Polynomial.C (umemuraNormalization m n) * (umemuraMatrix m n κ).det

def todaBilinear {R : Type*} [CommRing R] (t d U U1 U2 V V1 V2 : R) : R :=
  t*(U2*V-2*U1*V1+U*V2)+(U1*V+U*V1)-d*(U1*V-U*V1)

abbrev RF := RatFunc ℂ

abbrev rp : ℂ[X] →+* RF := algebraMap _ _

abbrev rc : ℂ →+* RF := algebraMap _ _

def rt : RF := rp Polynomial.X

def rd (f : RF) : RF :=
  rp (f.num.derivative*f.denom-f.num*f.denom.derivative)/(rp f.denom)^2

def ld (f : RF) : RF := rd f/f

def rfSigmaEq (σ : RF) (a b c : ℂ) : Prop :=
    (rt*rd (rd σ))^2 =
      (2*(rd σ)^2+(rc (a+b+c)-rt)*rd σ+σ)^2-
        4*rd σ*(rd σ+rc a)*(rd σ+rc b)*(rd σ+rc c)

def sigmaBase (a b c : ℂ) : RF := rt^2/16-rc (a+b+c)*rt/4+rc (a*b)

def sigmaLog (f : ℂ[X]) (a b c : ℂ) : RF := rt*ld (rp f)+sigmaBase a b c

end
end LaguerrePaperSpec

namespace PainlevePaperSpec
open HahnSeries
noncomputable section

abbrev LS := LaurentSeries ℂ

def C (c : ℂ) : LS := HahnSeries.single 0 c

def t : LS := HahnSeries.single 1 1

def z (z0 : ℂ) : LS := C z0+t

def deriv (f : LS) : LS := LaurentSeries.derivative ℂ f

def Lead (f : LS) (n : ℤ) (c : ℂ) : Prop := f.orderTop=n ∧ f.leadingCoeff=c

def SigmaEq (f : LS) (z0 ν1 ν2 ν3 : ℂ) : Prop :=
  (z z0*deriv (deriv f))^2 =
    (2*(deriv f)^2+(C ν1+C ν2+C ν3-z z0)*deriv f+f)^2 -
      4*deriv f*(deriv f+C ν1)*(deriv f+C ν2)*(deriv f+C ν3)

end
end PainlevePaperSpec

