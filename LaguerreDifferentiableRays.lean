module
public import LaguerrePublishedFactors
public import LaguerreSignedRays
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Filter Finset
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem simpleSlice_branch_differentiable (F : ℂ × ℂ→ℂ) (p : ℂ[X]) (w : ℂ)
    (hc : ContDiff ℂ 1 F) (hF : ∀ x : ℂ, F (0,x)=p.eval x)
    (hr : p.eval w=0) (hd : p.derivative.eval w≠0) :
    ∃ u : ℂ→ℂ, u 0=w ∧ DifferentiableAt ℂ u 0 ∧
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
  refine ⟨u,hc0.implicitFunction_apply_self _ _,(hc0.contDiffAt_implicitFunction _ _).differentiableAt (by norm_num),?_⟩
  have h := hc0.eventually_apply_implicitFunction (by norm_num) hinv
  rw [hF w,hr] at h
  exact h


theorem edge_root_branch_differentiable (P : BiPoly) (h L e0 e1 r0 r1 : ℕ)
    (hb : ∀ e∈P.support, ∀ r∈(P.coeff e).support, L ≤ e+h*r)
    (hh : 0<h) (hediff : e0=e1+h)
    (he0 : e0+h*r0=L) (he1 : e1+h*r1=L)
    (hc0 : ((P.coeff e0).coeff r0)≠0) (hc1 : ((P.coeff e1).coeff r1)≠0)
    (hs : ∀ e∈P.support, ∀ r∈(P.coeff e).support,
      e+h*r=L → (e=e0 ∧ r=r0) ∨ (e=e1 ∧ r=r1))
    (w : ℂ) (hw : w≠0) (hr : ((P.coeff e0).coeff r0)*w^h + ((P.coeff e1).coeff r1)=0) :
    ∃ u : ℂ→ℂ, u 0=w ∧ DifferentiableAt ℂ u 0 ∧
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
  obtain ⟨u,hu,hcont,hevent⟩ := simpleSlice_branch_differentiable F p w hc hF hp hd
  refine ⟨u,hu,hcont,?_⟩
  filter_upwards [hevent] with t ht
  rw [edgeRescaled_identity P h L hb]
  change edgeRescaled P h L t (u t)=0 at ht
  rw [ht,mul_zero]

theorem boundary_root_branch_differentiable (P : BiPoly) {j n k : ℕ} (hk : 0<k)
    (hkj : k ≤ j) (hkn : k ≤ n)
    (hver : ∀ r, r ≤ j → r ≤ n → ((P.coeff (vertexExponent j n r)).coeff r)≠0)
    (hsupp : ∀ e r, ((P.coeff e).coeff r)≠0 →
      ((vertexExponent j n k:ℤ)+edgeWeight j n k*k  ≤  (e:ℤ)+edgeWeight j n k*r) ∧
      ((vertexExponent j n k:ℤ)+edgeWeight j n k*k = (e:ℤ)+edgeWeight j n k*r ↔
        (r=k ∨ r+1=k) ∧ e=vertexExponent j n r))
    (w : ℂ) (hw : w≠0)
    (hr : ((P.coeff (vertexExponent j n (k-1))).coeff (k-1))*w^(edgeWidth j n k) +
      ((P.coeff (vertexExponent j n k)).coeff k)=0) :
    ∃ u : ℂ→ℂ, u 0=w ∧ DifferentiableAt ℂ u 0 ∧
      (∀ᶠ t in 𝓝 (0:ℂ), (P.map (Polynomial.evalRingHom (t^(edgeWidth j n k)))).eval (t*u t)=0) := by
  let h := edgeWidth j n k
  let e0 := vertexExponent j n (k-1)
  let e1 := vertexExponent j n k
  let L := e1+h*k
  have hdiff : e0=e1+h := vertexExponent_diff hk hkj hkn
  have hh : 0<h := edgeWidth_pos hkj hkn
  have hcast : (h:ℤ)=edgeWeight j n k := edgeWidth_int hkj hkn
  have he0 : e0+h*(k-1)=L := by
    rw [hdiff]
    calc
      _ = e1+h*((k-1)+1) := by ring
      _ = L := by rw [show k-1+1=k by omega]
  have he1 : e1+h*k=L := rfl
  have hc0 := hver (k-1) (by omega) (by omega)
  have hc1 := hver k hkj hkn
  have hb (e : ℕ) (he : e∈P.support) (r : ℕ) (hr : r∈(P.coeff e).support) : L ≤ e+h*r := by
    have hbound := (hsupp e r (Polynomial.mem_support_iff.mp hr)).1
    rw [←hcast] at hbound
    exact_mod_cast hbound
  have hs (e : ℕ) (he : e∈P.support) (r : ℕ) (hr : r∈(P.coeff e).support)
      (heq : e+h*r=L) : (e=e0 ∧ r=k-1) ∨ (e=e1 ∧ r=k) := by
    have hsupp' := (hsupp e r (Polynomial.mem_support_iff.mp hr)).2
    rw [←hcast] at hsupp'
    have hh' : (vertexExponent j n k:ℤ)+(h:ℤ)*k=(e:ℤ)+(h:ℤ)*r := by
      exact_mod_cast heq.symm
    obtain ⟨hrk,he⟩ := hsupp'.mp hh'
    rcases hrk with hrk|hrk
    · subst r
      exact Or.inr ⟨he,rfl⟩
    · have hrr : r=k-1 := by omega
      subst r
      exact Or.inl ⟨he,rfl⟩
  exact edge_root_branch_differentiable P h L e0 e1 (k-1) k hb hh hdiff he0 he1 hc0 hc1 hs w hw hr

theorem firstRegime_root_branch_differentiable {m n j k : ℕ} (hj : j ≤ m+1)
    (hk : 0<k) (hkj : k ≤ j) (hkn : k ≤ n) (w : ℂ) (hw : w≠0)
    (hr : (((deformedWronskian m n j).coeff (vertexExponent j n (k-1))).coeff (k-1))*w^(edgeWidth j n k)+
      (((deformedWronskian m n j).coeff (vertexExponent j n k)).coeff k)=0) :
    ∃ u : ℂ→ℂ, u 0=w ∧ DifferentiableAt ℂ u 0 ∧
      (∀ᶠ t in 𝓝 (0:ℂ), (laguerreT m n (t^(edgeWidth j n k)-j-n)).eval (t*u t)=0) := by
  obtain ⟨u,hu,hcont,hevent⟩ := boundary_root_branch_differentiable (deformedWronskian m n j) hk hkj hkn
    (fun r hrj hrn => deformedWronskian_vertex_nonzero hj hrn hrj)
    (fun e r hne => deformedWronskian_edge_support hj hk hkj hkn hne) w hw hr
  exact ⟨u,hu,hcont,by simpa only [deformedWronskian_specialize_T] using hevent⟩

theorem secondRegime_root_branch_differentiable {m n j k : ℕ} (hn : 0<n)
    (hj1 : m+1<j) (hj2 : j ≤ m+n+1) (hk : 0<k)
    (hkj : k ≤ m+n+1-j) (hkn : k ≤ m+1) (w : ℂ) (hw : w≠0)
    (hr : (((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) (k-1))).coeff (k-1))*
      w^(edgeWidth (m+n+1-j) (m+1) k)+
      (((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) k)).coeff k)=0) :
    ∃ u : ℂ→ℂ, u 0=w ∧ DifferentiableAt ℂ u 0 ∧
      (∀ᶠ t in 𝓝 (0:ℂ), (laguerreT m n (t^(edgeWidth (m+n+1-j) (m+1) k)-j-n)).eval (t*u t)=0) := by
  obtain ⟨u,hu,hcont,hevent⟩ := boundary_root_branch_differentiable (deformedWronskian m n j) hk hkj hkn
    (fun r hrj hrn => secondRegime_vertex_nonzero hn hj1 hj2 hrn hrj)
    (fun e r hne => secondRegime_edge_support hn hj1 hj2 hk hkj hkn hne) w hw hr
  exact ⟨u,hu,hcont,by simpa only [deformedWronskian_specialize_T] using hevent⟩

theorem normalize_signed_ray_differentiable (F : ℂ→ℂ→ℂ) (a b : ℂ) (h k : ℕ) (hh : 0<h)
    (ha : a≠0) (hquot : ∃ z : ℂ, CPositive z ∧ -b/a=(-1:ℂ)^k*z)
    (hbranch : ∀ x : ℂ, x≠0 → a*x^h+b=0 →
      ∃ u : ℂ→ℂ, u 0=x ∧ DifferentiableAt ℂ u 0 ∧ (∀ᶠ t in 𝓝 (0:ℂ), F (t^h) (t*u t)=0)) :
    ∃ ρ : ℝ, 0<ρ ∧ -b/a=(-1:ℂ)^k*(ρ:ℂ)^h ∧
      ∀ (σ w : ℂ), σ≠0 → w^h=σ*(-1:ℂ)^k →
      ∃ v : ℂ→ℂ, v 0=w ∧ DifferentiableAt ℂ v 0 ∧
        (∀ᶠ t in 𝓝 (0:ℂ), F (σ*t^h) ((ρ:ℂ)*t*v t)=0) := by
  obtain ⟨z,⟨x,hx,he⟩,hq⟩ := hquot
  let ρ : ℝ := x^((h:ℝ)⁻¹)
  have hρ : 0<ρ := Real.rpow_pos_of_pos hx _
  have hpow : ρ^h=x := Real.rpow_inv_natCast_pow hx.le (Nat.ne_of_gt hh)
  have hρC : (ρ:ℂ)≠0 := by exact_mod_cast ne_of_gt hρ
  have hpowC : (ρ:ℂ)^h=z := by rw [he,←Complex.ofReal_pow,hpow]
  refine ⟨ρ,hρ,by rw [hpowC,hq],?_⟩
  intro σ w hσ hw
  obtain ⟨S,hS,hs⟩ := binomial_rootset 1 (-σ) h one_ne_zero (neg_ne_zero.mpr hσ) hh
  have hS' : S.Nonempty := Finset.card_pos.mp (hS.symm ▸ hh)
  obtain ⟨ζ,hζ⟩ := hS'
  obtain ⟨hζn,hζpoly⟩ := hs ζ hζ
  have hζpow : ζ^h=σ := by rw [one_mul,←sub_eq_add_neg] at hζpoly; exact sub_eq_zero.mp hζpoly
  have hwn : w≠0 := by
    intro hz
    rw [hz,zero_pow (Nat.ne_of_gt hh)] at hw
    exact (mul_ne_zero hσ (pow_ne_zero _ (by norm_num))) hw.symm
  let w0 := (ρ:ℂ)*w/ζ
  have hw0 : w0≠0 := div_ne_zero (mul_ne_zero hρC hwn) hζn
  have hw0pow : w0^h=-b/a := by
    unfold w0
    rw [div_pow,mul_pow,hζpow,hw,hpowC,hq]
    field_simp [hσ]
  have hr : a*w0^h+b=0 := by rw [hw0pow]; field_simp [ha]; ring
  obtain ⟨u,hu,hcont,hevent⟩ := hbranch w0 hw0 hr
  let v := fun t : ℂ => ζ*u (ζ*t)/(ρ:ℂ)
  have hv0 : v 0=w := by
    unfold v
    rw [mul_zero,hu]
    unfold w0
    field_simp [hζn,hρC]
  have hvcont : DifferentiableAt ℂ v 0 := by
    have hc : DifferentiableAt ℂ (fun t : ℂ=>ζ*t) 0 := (differentiableAt_id : DifferentiableAt ℂ (fun t:ℂ=>t) 0).const_mul ζ
    have hcont' : DifferentiableAt ℂ u (ζ*0) := by simpa using hcont
    have hco := hcont'.comp 0 hc
    exact (hco.const_mul ζ).div_const _
  refine ⟨v,hv0,hvcont,?_⟩
  have ht : Tendsto (fun t : ℂ=>ζ*t) (𝓝 0) (𝓝 0) := by
    simpa using (continuousAt_const.mul (continuousAt_id : ContinuousAt (fun t : ℂ=>t) 0)).tendsto (f:=fun t : ℂ=>ζ*t)
  have hres := ht.eventually hevent
  filter_upwards [hres] with t ht
  rw [mul_pow,hζpow] at ht
  have heq : (ρ:ℂ)*t*v t=(ζ*t)*u (ζ*t) := by
    unfold v
    field_simp [hρC]
  rwa [heq]

def normalizedLaguerreRay_differentiable (m n j J N r k : ℕ) : Prop :=
  ∃ ρ : ℝ, 0<ρ ∧
    -(((deformedWronskian m n j).coeff (vertexExponent J N r)).coeff r) /
      (((deformedWronskian m n j).coeff (vertexExponent J N (r-1))).coeff (r-1)) =
        (-1:ℂ)^k*(ρ:ℂ)^(edgeWidth J N r) ∧
    ∀ (σ w : ℂ), σ≠0 → w^(edgeWidth J N r)=σ*(-1:ℂ)^k →
      ∃ v : ℂ→ℂ, v 0=w ∧ DifferentiableAt ℂ v 0 ∧
        (∀ᶠ t in 𝓝 (0:ℂ),
          (laguerreT m n (σ*t^(edgeWidth J N r)-j-n)).eval ((ρ:ℂ)*t*v t)=0)

theorem firstRegime_normalized_rays_differentiable {m n j r : ℕ} (hj : j ≤ m+1)
    (hr : 0<r) (hrn : r ≤ n) (hrj : r ≤ j) :
    normalizedLaguerreRay_differentiable m n j j n r (n+r) := by
  unfold normalizedLaguerreRay_differentiable
  let F : ℂ→ℂ→ℂ := fun δ z => (laguerreT m n (δ-j-n)).eval z
  exact normalize_signed_ray_differentiable F _ _ _ _ (edgeWidth_pos hrj hrn)
    (deformedWronskian_vertex_nonzero hj (by omega : r-1 ≤ n) (by omega : r-1 ≤ j))
    (firstRegime_coefficient_ratio_sign hj hr hrn hrj)
    (fun w hw hroot => firstRegime_root_branch_differentiable hj hr hrj hrn w hw hroot)

theorem secondRegime_normalized_rays_differentiable {m n j r : ℕ} (hn : 0<n) (hj1 : m+1<j)
    (hj2 : j ≤ m+n+1) (hr : 0<r) (hrn : r ≤ m+1) (hrj : r ≤ m+n+1-j) :
    normalizedLaguerreRay_differentiable m n j (m+n+1-j) (m+1) r (n+(j-m+r-1)) := by
  unfold normalizedLaguerreRay_differentiable
  let F : ℂ→ℂ→ℂ := fun δ z => (laguerreT m n (δ-j-n)).eval z
  exact normalize_signed_ray_differentiable F _ _ _ _ (edgeWidth_pos hrj hrn)
    (secondRegime_vertex_nonzero hn hj1 hj2 (by omega : r-1 ≤ m+1) (by omega : r-1 ≤ m+n+1-j))
    (secondRegime_coefficient_ratio_sign hn hj1 hj2 hr hrn hrj)
    (fun w hw hroot => secondRegime_root_branch_differentiable hn hj1 hj2 hr hrj hrn w hw hroot)

end
end LaguerreDiscriminant
