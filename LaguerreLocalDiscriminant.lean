module
public import LaguerrePartialResultant
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Filter Finset
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

/-- The ordered-pair valuation of the cluster discriminant under a common
ramification. The sum excludes the diagonal. -/
def clusterOrder {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι→ℕ) : ℕ :=
    ∑ i : ι, ∑ j∈Finset.univ.erase i, min (q i) (q j)

theorem cluster_resultant_continuous_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : C0[X]) (d : ℕ) (q : ι→ℕ) (u : ι→ℂ→ℂ)
    (hc : ∀ i,ContinuousAt (u i) 0)
    (he : ∀ᶠ t in 𝓝[≠] (0:ℂ), (f.map (evalC0 t)).natDegree=d ∧
        f.map (evalC0 t)≠0 ∧
        (∀ i,(f.map (evalC0 t)).eval (t^(q i)*u i t)=0) ∧
        Function.Injective (fun i=>t^(q i)*u i t)) :
    ∃ H : ℂ→ℂ, ContinuousAt H 0 ∧
      (∀ᶠ t in 𝓝[≠] (0:ℂ),
        evalC0 t (f.resultant f.derivative d (d-1)) = t^(clusterOrder q)*H t) := by
  classical
  let z : ι→C0 := fun i=>scaledRootC0 (q i) (u i) (hc i)
  let p : C0[X] := ∏ i : ι,(X-Polynomial.C (z i))
  let g := f /ₘ p
  let Hc : C0 :=
    g.resultant f.derivative (d-Fintype.card ι) (d-1) *
      (∏ i : ι,g.eval (z i)) *
      (∏ i : ι,∏ j∈Finset.univ.erase i,
        scaledDifferenceC0 (q i) (q j) (u i) (u j) (hc i) (hc j))
  have hp : p.Monic := Polynomial.monic_prod_X_sub_C _ _
  refine ⟨Hc.val,Hc.property,?_⟩
  filter_upwards [he] with t ht
  obtain ⟨hd,hf,hroots,hinj⟩ := ht
  let φ := evalC0 t
  let f' := f.map φ
  let z' : ι→ℂ := fun i=>t^(q i)*u i t
  let p' := ∏ i : ι,(X-Polynomial.C (z' i))
  let g' := f' /ₘ p'
  have hz : ∀ i,φ (z i)=z' i := fun i=>rfl
  have hpm : p.map φ=p' := by
    unfold p p'
    simp [Polynomial.map_prod,hz]
  have hgm : g.map φ=g' := by
    unfold g g'
    rw [Polynomial.map_divByMonic φ hp,hpm]
  have hpartial := partial_root_resultant z' f' hf hinj hroots
  have hpartial' : derivativeResultant f' =
    g'.resultant f'.derivative (d-Fintype.card ι) (d-1)*
      (∏ i : ι,g'.eval (z' i))*(∏ i : ι,∏ j∈univ.erase i,(z' i-z' j)) := by
    dsimp [p',g',f'] at hpartial ⊢
    rwa [hd] at hpartial
  have hdiff : (∏ i : ι,∏ j∈univ.erase i,(z' i-z' j)) =
      t^(clusterOrder q)*
        (∏ i : ι,∏ j∈univ.erase i,φ (scaledDifferenceC0 (q i) (q j) (u i) (u j) (hc i) (hc j))) := by
    calc
      _ = ∏ i : ι,∏ j ∈ univ.erase i,
          t^(min (q i) (q j))*φ (scaledDifferenceC0 (q i) (q j) (u i) (u j) (hc i) (hc j)) := by
        apply Finset.prod_congr rfl
        intro i hi
        apply Finset.prod_congr rfl
        intro j hj
        exact scaledDifference_identity (q i) (q j) (u i) (u j) (hc i) (hc j) t
      _ = _ := by
        simp_rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
        unfold clusterOrder
        ring
  change φ (f.resultant f.derivative d (d-1)) = t^(clusterOrder q)*φ Hc
  rw [←Polynomial.resultant_map_map,←Polynomial.derivative_map]
  change f'.resultant f'.derivative d (d-1)=_
  rw [←hd]
  change derivativeResultant f'=_
  rw [hpartial',hdiff]
  unfold Hc
  simp only [map_mul,map_prod,←Polynomial.resultant_map_map,←Polynomial.derivative_map,hgm]
  have hev (i : ι) : φ (g.eval (z i))=g'.eval (z' i) := by
    rw [←Polynomial.eval₂_id,Polynomial.hom_eval₂,RingHom.comp_id,hz,←Polynomial.eval_map, hgm]
  simp_rw [hev]
  rw [hgm,←Polynomial.derivative_map]
  change _ = t^(clusterOrder q)*(g'.resultant f'.derivative (d-Fintype.card ι) (d-1)*
    (∏ i : ι,g'.eval (z' i))*(∏ i : ι,∏ j∈univ.erase i,φ (scaledDifferenceC0 (q i) (q j) (u i) (u j) (hc i) (hc j))))
  ring

/-- A polynomial which is t^E times a continuous function near zero has
at least that root multiplicity. -/
theorem polynomial_order_of_continuous_factor (P : ℂ[X]) (hP : P≠0) (E : ℕ)
    (H : ℂ→ℂ) (hc : ContinuousAt H 0)
    (he : ∀ᶠ t in 𝓝[≠] (0:ℂ), P.eval t=t^E*H t) :
    E ≤ P.rootMultiplicity 0 := by
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree']
  by_contra hnot
  let m := P.natTrailingDegree
  have hm : m<E := by omega
  have hd : (X:ℂ[X])^m∣P := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi
  obtain ⟨Q,hQ⟩ := hd
  have hQ0 : Q.eval 0≠0 := by
    have hh := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP
    rw [show P.natTrailingDegree=m by rfl,hQ] at hh
    have hcoeff := Polynomial.coeff_X_pow_mul Q m 0
    simp only [zero_add] at hcoeff
    rw [hcoeff] at hh
    simpa [←Polynomial.coeff_zero_eq_eval_zero] using hh
  have hrel : ∀ᶠ t in 𝓝[≠] (0:ℂ), Q.eval t=t^(E-m)*H t := by
    filter_upwards [he,self_mem_nhdsWithin] with t ht htn
    have htn' : t≠0 := by simpa using htn
    rw [hQ,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,show E=m+(E-m) by omega,
      pow_add,mul_assoc] at ht
    exact mul_left_cancel₀ (pow_ne_zero _ htn') ht
  have hlimQ : Tendsto (fun t : ℂ=>Q.eval t) (𝓝[≠] 0) (𝓝 (Q.eval 0)) :=
      Q.continuous.continuousAt.continuousWithinAt
  have hlimH : Tendsto (fun t : ℂ=>t^(E-m)*H t) (𝓝[≠] 0) (𝓝 0) := by
    have hh := (continuousAt_id.pow (E-m)).mul hc
    have ht : Tendsto (fun t : ℂ=>t^(E-m)*H t) (𝓝[≠] 0) (𝓝 ((0:ℂ)^(E-m)*H 0)) := hh.continuousWithinAt
    simpa [show E-m≠0 by omega] using ht
  have hrel' : (fun t=>Q.eval t) =ᶠ[𝓝[≠] (0:ℂ)] (fun t=>t^(E-m)*H t) := hrel
  have heq := tendsto_nhds_unique hlimQ (hlimH.congr' hrel'.symm)
  exact hQ0 heq

end
end LaguerreDiscriminant
