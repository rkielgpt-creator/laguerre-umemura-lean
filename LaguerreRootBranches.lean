module
public import LaguerreEdgeInitial
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Filter
open scoped Topology
noncomputable section

/-- A simple root in a polynomial slice of a continuously differentiable
two-variable equation persists as a continuously differentiable local branch. -/
theorem simpleSlice_branch (F : ℂ × ℂ→ℂ) (p : ℂ[X]) (w : ℂ)
    (hc : ContDiff ℂ 1 F) (hF : ∀ x : ℂ, F (0,x)=p.eval x)
    (hr : p.eval w=0) (hd : p.derivative.eval w≠0) :
    ∃ u : ℂ→ℂ, u 0=w ∧ ContinuousAt u 0 ∧
      (∀ᶠ t in 𝓝 (0:ℂ), F (t,u t)=0) := by
  let d := p.derivative.eval w
  have hc0 : ContDiffAt ℂ 1 F (0,w) := hc.contDiffAt
  have hF' := (hc0.differentiableAt (by norm_num)).hasFDerivAt
  have hinner : HasFDerivAt (fun x : ℂ => ((0:ℂ),x)) (ContinuousLinearMap.inr ℂ ℂ ℂ) w :=
    hasFDerivAt_prodMk_right (𝕜:=ℂ) 0 w
  have hcomp := hF'.comp w hinner
  have hfun : (F ∘ fun x : ℂ => ((0:ℂ),x)) = (fun x => p.eval x) := funext hF
  rw [hfun] at hcomp
  have hpart : (fderiv ℂ F (0,w) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ) =
      ContinuousLinearMap.toSpanSingleton ℂ d := hcomp.unique (p.hasDerivAt w).hasFDerivAt
  have hinv : (fderiv ℂ F (0,w) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ).IsInvertible := by
    rw [hpart]
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := ContinuousLinearMap.toSpanSingleton ℂ d⁻¹)
    · ext x
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,
        ContinuousLinearMap.id_apply]
      rw [mul_assoc,inv_mul_cancel₀ hd,mul_one]
    · ext x
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,
        ContinuousLinearMap.id_apply]
      rw [mul_assoc,mul_inv_cancel₀ hd,mul_one]
  let u := hc0.implicitFunction (by norm_num) hinv
  refine ⟨u,hc0.implicitFunction_apply_self _ _,(hc0.contDiffAt_implicitFunction _ _).continuousAt,?_⟩
  have h := hc0.eventually_apply_implicitFunction (by norm_num) hinv
  rw [hF w,hr] at h
  exact h

/-- An initial binomial with positive exponent gap has only simple
nonzero roots, even with the initial monomial factor retained. -/
theorem initialBinomial_simple (a b w : ℂ) (e h : ℕ)
    (ha : a≠0) (hh : 0<h) (hw : w≠0) (hr : a*w^h+b=0) :
    let p : ℂ[X] := X^e*(Polynomial.C a*X^h+Polynomial.C b)
    p.eval w=0 ∧ p.derivative.eval w≠0 := by
  dsimp
  constructor
  · simp [hr]
  · rw [Polynomial.derivative_mul,Polynomial.derivative_add,Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow,Polynomial.derivative_X_pow,Polynomial.derivative_C]
    simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_C,Polynomial.eval_zero,hr,mul_zero,zero_add,add_zero]
    exact mul_ne_zero (pow_ne_zero _ hw) (mul_ne_zero ha (mul_ne_zero (by exact_mod_cast (Nat.ne_of_gt hh) : (h:ℂ)≠0) (pow_ne_zero _ hw)))

/-- A nonzero root of the two-monomial initial form gives a local
branch of roots of the original bivariate polynomial, parametrized by δ=t^h. -/
theorem edge_root_branch (P : BiPoly) (h L e0 e1 r0 r1 : ℕ)
    (hb : ∀ e∈P.support, ∀ r∈(P.coeff e).support, L ≤ e+h*r)
    (hh : 0<h) (hediff : e0=e1+h)
    (he0 : e0+h*r0=L) (he1 : e1+h*r1=L)
    (hc0 : ((P.coeff e0).coeff r0)≠0) (hc1 : ((P.coeff e1).coeff r1)≠0)
    (hs : ∀ e∈P.support, ∀ r∈(P.coeff e).support,
      e+h*r=L → (e=e0 ∧ r=r0) ∨ (e=e1 ∧ r=r1))
    (w : ℂ) (hw : w≠0) (hr : ((P.coeff e0).coeff r0)*w^h + ((P.coeff e1).coeff r1)=0) :
    ∃ u : ℂ→ℂ, u 0=w ∧ ContinuousAt u 0 ∧
      (∀ᶠ t in 𝓝 (0:ℂ), (P.map (Polynomial.evalRingHom (t^h))).eval (t*u t)=0) := by
  let F : ℂ × ℂ→ℂ := fun v => edgeRescaled P h L v.1 v.2
  let a := (P.coeff e0).coeff r0
  let b := (P.coeff e1).coeff r1
  let p : ℂ[X] := X^e1*(Polynomial.C a*X^h+Polynomial.C b)
  have hc : ContDiff ℂ 1 F := edgeRescaled_contDiff P h L
  have hF : ∀ x : ℂ, F (0,x)=p.eval x := by
    intro x
    unfold F
    rw [edgeRescaled_zero P h L e0 e1 r0 r1 hb (by omega) he0 he1 hc0 hc1 hs]
    simp only [p,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_pow]
    change a*x^e0+b*x^e1=x^e1*(a*x^h+b)
    rw [hediff,pow_add]
    ring
  obtain ⟨hp,hd⟩ := initialBinomial_simple a b w e1 h hc0 hh hw hr
  obtain ⟨u,hu,hcont,hevent⟩ := simpleSlice_branch F p w hc hF hp hd
  refine ⟨u,hu,hcont,?_⟩
  filter_upwards [hevent] with t ht
  rw [edgeRescaled_identity P h L hb]
  change edgeRescaled P h L t (u t)=0 at ht
  rw [ht,mul_zero]

end
end LaguerreDiscriminant
