module
public import LaguerreRootSimplicity
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Filter Finset
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem cluster_resultant_continuous_factor_vanish {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : C0[X]) (d : ℕ) (q : ι→ℕ) (u : ι→ℂ→ℂ)
    (hc : ∀ i,ContinuousAt (u i) 0)
    (hq : ∀ i,0<q i)
    (hd0 : (f.map (evalC0 0)).natDegree=d)
    (hf0 : f.map (evalC0 0)≠0)
    (hdiv : (X:ℂ[X])^(Fintype.card ι) ∣ f.map (evalC0 0))
    (w:ℂ) (hw:w≠0)
    (hr : (f.map (evalC0 0)).eval w=0)
    (hdr : (f.map (evalC0 0)).derivative.eval w=0)
    (he : ∀ᶠ t in 𝓝[≠] (0:ℂ), (f.map (evalC0 t)).natDegree=d ∧
        f.map (evalC0 t)≠0 ∧
        (∀ i,(f.map (evalC0 t)).eval (t^(q i)*u i t)=0) ∧
        Function.Injective (fun i=>t^(q i)*u i t)) :
    ∃ H : ℂ→ℂ, ContinuousAt H 0 ∧ H 0=0 ∧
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
  refine ⟨Hc.val,Hc.property,?_,?_⟩
  · let f0 := f.map (evalC0 0)
    let p0 : ℂ[X] := X^(Fintype.card ι)
    let g0 := f0 /ₘ p0
    have hz (i:ι) : evalC0 0 (z i)=0 := by
      change (0:ℂ)^(q i)*u i 0=0
      simp [zero_pow (Nat.ne_of_gt (hq i))]
    have hp0 : p.map (evalC0 0)=p0 := by
      unfold p p0
      simp [Polynomial.map_prod,hz,Finset.prod_const]
    have hgm : g.map (evalC0 0)=g0 := by
      unfold g g0 f0
      rw [Polynomial.map_divByMonic _ hp,hp0]
    have he0 : f0=p0*g0 := by
      have hm : p0.Monic := (Polynomial.monic_X).pow _
      have he := Polynomial.modByMonic_add_div f0 p0
      rw [(Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr hdiv,zero_add] at he
      exact he.symm
    change f0≠0 at hf0
    change f0.natDegree=d at hd0
    have hg0 : g0≠0 := by
      intro h
      rw [he0,h,mul_zero] at hf0
      exact hf0 rfl
    have hdeg := congrArg Polynomial.natDegree he0
    rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hg0,Polynomial.natDegree_X_pow,hd0] at hdeg
    have hgd0 : g0.natDegree=d-Fintype.card ι := by omega
    have hgr : g0.eval w=0 := by
      change f0.eval w=0 at hr
      rw [he0,Polynomial.eval_mul] at hr
      unfold p0 at hr
      rw [Polynomial.eval_pow,Polynomial.eval_X] at hr
      exact (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ hw)
    have hres : g0.resultant f0.derivative (d-Fintype.card ι) (d-1)=0 := by
      have hzero : g0.resultant f0.derivative=0 :=
        Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hg0,common_root_not_coprime g0 f0.derivative w hgr hdr⟩
      have hdd : f0.derivative.natDegree=d-1 := by rw [Polynomial.natDegree_derivative,hd0]
      rwa [←hgd0,←hdd]
    change evalC0 0 Hc=0
    unfold Hc
    simp only [map_mul,map_prod,←Polynomial.resultant_map_map,←Polynomial.derivative_map,hgm]
    rw [hgm,←Polynomial.derivative_map]
    change g0.resultant f0.derivative (d-Fintype.card ι) (d-1)*_ * _=0
    rw [hres,zero_mul,zero_mul]
  ·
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


end
end LaguerreDiscriminant
