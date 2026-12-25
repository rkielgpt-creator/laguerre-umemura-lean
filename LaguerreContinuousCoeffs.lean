module
public import LaguerreResultantNonzero
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Filter Finset
open scoped Topology
noncomputable section

/-- We work with actual total functions continuous at zero, in their
pointwise commutative ring. No quotient or analytic assumption is added. -/
def localContinuous : Subring (ℂ→ℂ) where
  carrier := {f | ContinuousAt f 0}
  zero_mem' := continuousAt_const
  one_mem' := continuousAt_const
  add_mem' := fun hf hg=>hf.add hg
  mul_mem' := fun hf hg=>hf.mul hg
  neg_mem' := fun hf=>hf.neg

abbrev C0 := ↥localContinuous

def evalC0 (t : ℂ) : C0→+* ℂ where
  toFun f := f.val t
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def constC0 : ℂ→+* C0 where
  toFun c := ⟨fun _=>c,continuousAt_const⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def paramC0 (L : ℕ) (j : ℂ) : C0 :=
  ⟨fun t=>t^L-j,(continuousAt_id.pow _).sub continuousAt_const⟩

theorem evalC0_const (t c : ℂ) : evalC0 t (constC0 c)=c := rfl

theorem evalC0_param (t : ℂ) (L : ℕ) (j : ℂ) :
    evalC0 t (paramC0 L j)=t^L-j := rfl

def liftParameter (P : BiPoly) (L : ℕ) (j : ℂ) : C0[X] :=
  P.map (Polynomial.eval₂RingHom constC0 (paramC0 L j))

theorem liftParameter_specialize (P : BiPoly) (L : ℕ) (j t : ℂ) :
    (liftParameter P L j).map (evalC0 t)=P.map (Polynomial.evalRingHom (t^L-j)) := by
  unfold liftParameter
  rw [Polynomial.map_map]
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_map,Polynomial.coeff_map]
  simp only [RingHom.comp_apply,Polynomial.coe_evalRingHom,Polynomial.coe_eval₂RingHom]
  rw [Polynomial.hom_eval₂,evalC0_param]
  have h : (evalC0 t).comp constC0=RingHom.id ℂ := by ext x; rfl
  rw [h,Polynomial.eval₂_id]

def scaledRootC0 (q : ℕ) (u : ℂ→ℂ) (hu : ContinuousAt u 0) : C0 :=
    ⟨fun t=>t^q*u t,(continuousAt_id.pow _).mul hu⟩

def scaledDifferenceC0 (p q : ℕ) (u v : ℂ→ℂ) (hu : ContinuousAt u 0) (hv : ContinuousAt v 0) : C0 :=
  if hp : p ≤ q then
    ⟨fun t=>u t-t^(q-p)*v t,hu.sub ((continuousAt_id.pow _).mul hv)⟩
  else
    ⟨fun t=>t^(p-q)*u t-v t,((continuousAt_id.pow _).mul hu).sub hv⟩

theorem scaledDifference_identity (p q : ℕ) (u v : ℂ→ℂ) (hu : ContinuousAt u 0)
    (hv : ContinuousAt v 0) (t : ℂ) :
    t^p*u t-t^q*v t=t^(min p q)*evalC0 t (scaledDifferenceC0 p q u v hu hv) := by
  unfold scaledDifferenceC0
  by_cases h : p ≤ q
  · simp only [dif_pos h,min_eq_left h]
    change _ = t^p*(u t-t^(q-p)*v t)
    rw [mul_sub,←mul_assoc,←pow_add,show p+(q-p)=q by omega]
  · simp only [dif_neg h,min_eq_right (by omega : q ≤ p)]
    change _ = t^q*(t^(p-q)*u t-v t)
    rw [mul_sub,←mul_assoc,←pow_add,show q+(p-q)=p by omega]

end
end LaguerreDiscriminant
