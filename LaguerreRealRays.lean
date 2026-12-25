module
public import LaguerreNonzeroBranches
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Filter Asymptotics
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

def realRamify (h:ℕ) (ε:ℝ) : ℂ := (ε^(1/(h:ℝ)):ℝ)

theorem realRamify_tendsto {h:ℕ} (hh:0<h) :
    Tendsto (realRamify h) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)) := by
  have hpos : 0<1/(h:ℝ) := by positivity
  have hcont : ContinuousAt (fun e:ℝ=>e^(1/(h:ℝ))) 0 :=
    Real.continuousAt_rpow_const _ _ (Or.inr hpos.le)
  have h0 : (0:ℝ)^(1/(h:ℝ))=0 := Real.zero_rpow hpos.ne'
  have ht : Tendsto (fun e:ℝ=>e^(1/(h:ℝ))) (𝓝 (0:ℝ)) (𝓝 (0:ℝ)) := by
    have H := hcont.tendsto
    change Tendsto _ _ (𝓝 ((0:ℝ)^(1/(h:ℝ)))) at H
    rw [h0] at H
    exact H
  have hC := Complex.continuous_ofReal.continuousAt (x:=0)
  have H : Tendsto (fun e:ℝ=>((e^(1/(h:ℝ)):ℝ):ℂ)) (𝓝 (0:ℝ)) (𝓝 (0:ℂ)) := by
    change Tendsto (Complex.ofReal ∘ fun e:ℝ=>e^(1/(h:ℝ))) _ _
    simpa using hC.tendsto.comp ht
  exact H.mono_left nhdsWithin_le_nhds

theorem realRamify_pow {h:ℕ} (hh:0<h) {ε:ℝ} (he:0≤ε) :
    realRamify h ε ^h=(ε:ℂ) := by
  have hhn : (h:ℝ)≠0 := by exact_mod_cast Nat.ne_of_gt hh
  unfold realRamify
  rw [←Complex.ofReal_pow,←Real.rpow_mul_natCast he,div_mul_cancel₀ _ hhn,Real.rpow_one]

theorem realRamify_sq {h:ℕ} {ε:ℝ} (he:0≤ε) :
    realRamify h ε ^2=((ε^(2/(h:ℝ)):ℝ):ℂ) := by
  unfold realRamify
  rw [←Complex.ofReal_pow,←Real.rpow_mul_natCast he]
  push_cast
  congr 2
  ring

theorem ray_error_to_real {h m n j:ℕ} (hh:0<h) (ρ:ℝ) (σ w:ℂ) (v:ℂ→ℂ)
    (he:∀ᶠ t in 𝓝 (0:ℂ),(laguerreT m n (σ*t^h-j-n)).eval ((ρ:ℂ)*t*v t)=0)
    (herr:(fun t:ℂ=>(ρ:ℂ)*t*v t-(ρ:ℂ)*t*w)=O[𝓝 (0:ℂ)] (fun t:ℂ=>t^2)) :
    ∃ z:ℝ→ℂ,
      (∀ᶠ (ε:ℝ) in 𝓝[>] (0:ℝ), (laguerreT m n (σ*(ε:ℂ)-j-n)).eval (z ε)=0) ∧
      (fun ε:ℝ=>z ε-(ρ:ℂ)*((ε^(1/(h:ℝ)):ℝ):ℂ)*w)=O[𝓝[>] (0:ℝ)]
        (fun ε:ℝ=>((ε^(2/(h:ℝ)):ℝ):ℂ)) := by
  let z:ℝ→ℂ := fun ε => (ρ:ℂ)*realRamify h ε*v (realRamify h ε)
  refine ⟨z,?_,?_⟩
  · have ht := (realRamify_tendsto hh).eventually he
    filter_upwards [ht,self_mem_nhdsWithin] with ε hε hpos
    have he' : 0≤ε := (show 0<ε from hpos).le
    change (laguerreT m n (σ*realRamify h ε^h-j-n)).eval (z ε)=0 at hε
    rw [realRamify_pow hh he'] at hε
    exact hε
  · have ht := herr.comp_tendsto (realRamify_tendsto hh)
    refine ht.congr' (Filter.EventuallyEq.rfl) ?_
    filter_upwards [self_mem_nhdsWithin] with ε hpos
    exact realRamify_sq (show 0<ε from hpos).le

theorem firstRegime_real_ray_error {m n j r:ℕ} (hj:j≤m+1) (hr:0<r) (hrn:r≤n) (hrj:r≤j) :
    ∃ ρ:ℝ, 0<ρ ∧ ∀ σ w:ℂ, σ≠0→w^(edgeWidth j n r)=σ*(-1:ℂ)^(n+r) →
      ∃ z:ℝ→ℂ,
        (∀ᶠ (ε:ℝ) in 𝓝[>] (0:ℝ),(laguerreT m n (σ*(ε:ℂ)-j-n)).eval (z ε)=0) ∧
        (fun ε:ℝ=>z ε-(ρ:ℂ)*((ε^(1/(edgeWidth j n r:ℝ)):ℝ):ℂ)*w)=O[𝓝[>] (0:ℝ)]
          (fun ε:ℝ=>((ε^(2/(edgeWidth j n r:ℝ)):ℝ):ℂ)) := by
  obtain ⟨ρ,hρ,hbranch⟩ := firstRegime_ray_error hj hr hrn hrj
  refine ⟨ρ,hρ,?_⟩
  intro σ w hσ hw
  obtain ⟨v,_,he,he'⟩ := hbranch σ w hσ hw
  exact ray_error_to_real (edgeWidth_pos hrj hrn) ρ σ w v he he'

theorem secondRegime_real_ray_error {m n j r:ℕ} (hn:0<n) (hj1:m+1<j) (hj2:j≤m+n+1)
    (hr:0<r) (hrn:r≤m+1) (hrj:r≤m+n+1-j) :
    ∃ ρ:ℝ, 0<ρ ∧ ∀ σ w:ℂ, σ≠0→w^(edgeWidth (m+n+1-j) (m+1) r)=σ*(-1:ℂ)^(n+(j-m+r-1)) →
      ∃ z:ℝ→ℂ,
        (∀ᶠ (ε:ℝ) in 𝓝[>] (0:ℝ),(laguerreT m n (σ*(ε:ℂ)-j-n)).eval (z ε)=0) ∧
        (fun ε:ℝ=>z ε-(ρ:ℂ)*((ε^(1/(edgeWidth (m+n+1-j) (m+1) r:ℝ)):ℝ):ℂ)*w)=O[𝓝[>] (0:ℝ)]
          (fun ε:ℝ=>((ε^(2/(edgeWidth (m+n+1-j) (m+1) r:ℝ)):ℝ):ℂ)) := by
  obtain ⟨ρ,hρ,hbranch⟩ := secondRegime_ray_error hn hj1 hj2 hr hrn hrj
  refine ⟨ρ,hρ,?_⟩
  intro σ w hσ hw
  obtain ⟨v,_,he,he'⟩ := hbranch σ w hσ hw
  exact ray_error_to_real (edgeWidth_pos hrj hrn) ρ σ w v he he'

/-- A finite set of local root-ray bounds admits one uniform positive
constant and a common positive-parameter neighborhood. -/
theorem finite_real_ray_uniform {ι:Type*} [Fintype ι] (h:ι→ℕ) (f:ι→ℝ→ℂ)
    (hb:∀ i, f i=O[𝓝[>] (0:ℝ)] (fun ε:ℝ=>((ε^(2/(h i:ℝ)):ℝ):ℂ))) :
    ∃ C:ℝ, 0<C ∧ ∀ᶠ (ε:ℝ) in 𝓝[>] (0:ℝ), ∀ i, ‖f i ε‖≤C*ε^(2/(h i:ℝ)) := by
  classical
  choose c hc hcb using (fun i=> (hb i).exists_pos)
  let C:=1+∑ i,c i
  have hpos:0<C := by
    unfold C
    have hh : 0≤∑ i,c i := Finset.sum_nonneg (fun i _=>(hc i).le)
    linarith
  have hm (i:ι) : c i≤C := by
    have hh : c i≤∑ j,c j := Finset.single_le_sum (fun j _=>(hc j).le) (Finset.mem_univ i)
    unfold C
    linarith
  refine ⟨C,hpos,?_⟩
  filter_upwards [Filter.eventually_all.mpr (fun i=>(hcb i).bound),self_mem_nhdsWithin] with ε hε he
  intro i
  have hn:0≤ε := (show 0<ε from he).le
  have hp:0≤ε^(2/(h i:ℝ)) := Real.rpow_nonneg hn _
  have hh:=hε i
  rw [Complex.norm_of_nonneg hp] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (hm i) hp)

end
end LaguerreDiscriminant
