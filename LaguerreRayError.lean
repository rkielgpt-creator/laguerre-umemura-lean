module
public import LaguerreDifferentiableRays
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Filter Asymptotics
open scoped Topology
noncomputable section

theorem differentiable_ray_error (v:ℂ→ℂ) (w ρ:ℂ) (hv:v 0=w) (hd:DifferentiableAt ℂ v 0) :
    (fun t:ℂ=>ρ*t*v t-ρ*t*w)=O[𝓝 (0:ℂ)] (fun t:ℂ=>t^2) := by
  have h := hd.hasFDerivAt.isBigO_sub
  rw [hv] at h
  have h1 : (fun t:ℂ=>v t-w)=O[𝓝 (0:ℂ)] (fun t:ℂ=>t) := by simpa only [sub_zero] using h
  have h2 : (fun t:ℂ=>t)=O[𝓝 (0:ℂ)] (fun t:ℂ=>t) := Asymptotics.isBigO_refl _ _
  have h3 := (h2.mul h1).const_mul_left ρ
  convert h3 using 1
  · funext t
    ring
  · funext t
    ring

/-- Exact quadratic error in the ramified coordinate. For δ=t^h this is
the stronger exponent 2/h, in particular η=1/h in the root-ray statement. -/
theorem firstRegime_ray_error {m n j r:ℕ} (hj:j≤m+1) (hr:0<r) (hrn:r≤n) (hrj:r≤j) :
    ∃ ρ:ℝ, 0<ρ ∧ ∀ σ w:ℂ, σ≠0→w^(edgeWidth j n r)=σ*(-1:ℂ)^(n+r) →
      ∃ v:ℂ→ℂ, v 0=w ∧
        (∀ᶠ t in 𝓝 (0:ℂ), (laguerreT m n (σ*t^(edgeWidth j n r)-j-n)).eval ((ρ:ℂ)*t*v t)=0) ∧
        (fun t:ℂ=>(ρ:ℂ)*t*v t-(ρ:ℂ)*t*w)=O[𝓝 (0:ℂ)] (fun t:ℂ=>t^2) := by
  obtain ⟨ρ,hρ,_,hbranch⟩ := firstRegime_normalized_rays_differentiable hj hr hrn hrj
  refine ⟨ρ,hρ,?_⟩
  intro σ w hσ hw
  obtain ⟨v,hv,hd,he⟩ := hbranch σ w hσ hw
  exact ⟨v,hv,he,differentiable_ray_error v w ρ hv hd⟩

theorem secondRegime_ray_error {m n j r:ℕ} (hn:0<n) (hj1:m+1<j) (hj2:j≤m+n+1)
    (hr:0<r) (hrn:r≤m+1) (hrj:r≤m+n+1-j) :
    ∃ ρ:ℝ, 0<ρ ∧ ∀ σ w:ℂ, σ≠0→w^(edgeWidth (m+n+1-j) (m+1) r)=σ*(-1:ℂ)^(n+(j-m+r-1)) →
      ∃ v:ℂ→ℂ, v 0=w ∧
        (∀ᶠ t in 𝓝 (0:ℂ), (laguerreT m n (σ*t^(edgeWidth (m+n+1-j) (m+1) r)-j-n)).eval ((ρ:ℂ)*t*v t)=0) ∧
        (fun t:ℂ=>(ρ:ℂ)*t*v t-(ρ:ℂ)*t*w)=O[𝓝 (0:ℂ)] (fun t:ℂ=>t^2) := by
  obtain ⟨ρ,hρ,_,hbranch⟩ := secondRegime_normalized_rays_differentiable hn hj1 hj2 hr hrn hrj
  refine ⟨ρ,hρ,?_⟩
  intro σ w hσ hw
  obtain ⟨v,hv,hd,he⟩ := hbranch σ w hσ hw
  exact ⟨v,hv,he,differentiable_ray_error v w ρ hv hd⟩

end
end LaguerreDiscriminant
