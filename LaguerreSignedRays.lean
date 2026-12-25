module
public import LaguerreSecondSigns
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Filter Finset
open scoped Topology
noncomputable section

/-- Normalize a signed initial-binomial ray by the positive h-th root of
the magnitude of its coefficient quotient. The parameter may approach
the origin in any fixed nonzero complex direction σ. In particular σ=1
and σ=-1 give the two real parameter rays. -/
theorem normalize_signed_ray (F : ℂ→ℂ→ℂ) (a b : ℂ) (h k : ℕ) (hh : 0<h)
    (ha : a≠0) (hquot : ∃ z : ℂ, CPositive z ∧ -b/a=(-1:ℂ)^k*z)
    (hbranch : ∀ x : ℂ, x≠0 → a*x^h+b=0 →
      ∃ u : ℂ→ℂ, u 0=x ∧ ContinuousAt u 0 ∧ (∀ᶠ t in 𝓝 (0:ℂ), F (t^h) (t*u t)=0)) :
    ∃ ρ : ℝ, 0<ρ ∧ -b/a=(-1:ℂ)^k*(ρ:ℂ)^h ∧
      ∀ (σ w : ℂ), σ≠0 → w^h=σ*(-1:ℂ)^k →
      ∃ v : ℂ→ℂ, v 0=w ∧ ContinuousAt v 0 ∧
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
  have hvcont : ContinuousAt v 0 := by
    have hc : ContinuousAt (fun t : ℂ=>ζ*t) 0 := continuousAt_const.mul continuousAt_id
    have hco := hcont.comp_of_eq hc (by simp)
    exact (continuousAt_const.mul hco).div_const _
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

def normalizedLaguerreRay (m n j J N r k : ℕ) : Prop :=
  ∃ ρ : ℝ, 0<ρ ∧
    -(((deformedWronskian m n j).coeff (vertexExponent J N r)).coeff r) /
      (((deformedWronskian m n j).coeff (vertexExponent J N (r-1))).coeff (r-1)) =
        (-1:ℂ)^k*(ρ:ℂ)^(edgeWidth J N r) ∧
    ∀ (σ w : ℂ), σ≠0 → w^(edgeWidth J N r)=σ*(-1:ℂ)^k →
      ∃ v : ℂ→ℂ, v 0=w ∧ ContinuousAt v 0 ∧
        (∀ᶠ t in 𝓝 (0:ℂ),
          (laguerreT m n (σ*t^(edgeWidth J N r)-j-n)).eval ((ρ:ℂ)*t*v t)=0)

theorem firstRegime_normalized_rays {m n j r : ℕ} (hj : j ≤ m+1)
    (hr : 0<r) (hrn : r ≤ n) (hrj : r ≤ j) :
    normalizedLaguerreRay m n j j n r (n+r) := by
  unfold normalizedLaguerreRay
  let F : ℂ→ℂ→ℂ := fun δ z => (laguerreT m n (δ-j-n)).eval z
  exact normalize_signed_ray F _ _ _ _ (edgeWidth_pos hrj hrn)
    (deformedWronskian_vertex_nonzero hj (by omega : r-1 ≤ n) (by omega : r-1 ≤ j))
    (firstRegime_coefficient_ratio_sign hj hr hrn hrj)
    (fun w hw hroot => firstRegime_root_branch hj hr hrj hrn w hw hroot)

theorem secondRegime_normalized_rays {m n j r : ℕ} (hn : 0<n) (hj1 : m+1<j)
    (hj2 : j ≤ m+n+1) (hr : 0<r) (hrn : r ≤ m+1) (hrj : r ≤ m+n+1-j) :
    normalizedLaguerreRay m n j (m+n+1-j) (m+1) r (n+(j-m+r-1)) := by
  unfold normalizedLaguerreRay
  let F : ℂ→ℂ→ℂ := fun δ z => (laguerreT m n (δ-j-n)).eval z
  exact normalize_signed_ray F _ _ _ _ (edgeWidth_pos hrj hrn)
    (secondRegime_vertex_nonzero hn hj1 hj2 (by omega : r-1 ≤ m+1) (by omega : r-1 ≤ m+n+1-j))
    (secondRegime_coefficient_ratio_sign hn hj1 hj2 hr hrn hrj)
    (fun w hw hroot => secondRegime_root_branch hn hj1 hj2 hr hrj hrn w hw hroot)

end
end LaguerreDiscriminant
