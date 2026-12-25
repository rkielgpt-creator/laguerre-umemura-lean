module
public import LaguerreHermitePrefactor
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem full_root_resultant {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι→ℂ) (f : ℂ[X])
    (hf : f≠0) (hinj : Function.Injective z) (hroot : ∀ i,f.eval (z i)=0)
    (htot : f.natDegree=Fintype.card ι) :
    derivativeResultant f = f.leadingCoeff^(f.natDegree+(f.natDegree-1)) *
      (∏ i : ι, ∏ j ∈ univ.erase i, (z i-z j)) := by
  let p : ℂ[X] := ∏ i : ι, (X-Polynomial.C (z i))
  let g := f /ₘ p
  have hp : p.Monic := Polynomial.monic_prod_X_sub_C _ _
  have he : f=p*g := cluster_factorization z f hinj hroot
  have hg : g≠0 := by intro hz; rw [he,hz,mul_zero] at hf; exact hf rfl
  have hdeg := congrArg Polynomial.natDegree he
  rw [Polynomial.natDegree_mul hp.ne_zero hg,show p.natDegree=Fintype.card ι from cluster_polynomial_degree z] at hdeg
  have hg0 : g.natDegree=0 := by omega
  have hl : f.leadingCoeff=g.coeff 0 := by
    rw [he,Polynomial.leadingCoeff_mul,hp.leadingCoeff,one_mul]
    unfold Polynomial.leadingCoeff
    rw [hg0]
  have hgc : g=Polynomial.C f.leadingCoeff := by rw [hl]; exact Polynomial.eq_C_of_natDegree_eq_zero hg0
  have hr := partial_root_resultant_of_factor z f g hf he
  rw [hgc,htot,Nat.sub_self,Polynomial.resultant_C_left] at hr
  simp only [zero_mul,pow_zero,one_mul,Polynomial.eval_C,Finset.prod_const,Finset.card_univ] at hr
  rw [pow_add,htot]
  calc
    _ = _ := hr
    _ = _ := by ring

theorem scaled_full_resultant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℂ→ℂ[X]) (c : ℂ) (d : ℕ) (q : ι→ℕ) (u : ι→ℂ→ℂ)
    (hc : ∀ i, ContinuousAt (u i) 0)
    (he : ∀ᶠ t in 𝓝[≠] (0:ℂ), (f t).natDegree=d ∧ (f t).leadingCoeff=c ∧ f t≠0 ∧
      (∀ i,(f t).eval (t^(q i)*u i t)=0) ∧ Function.Injective (fun i=>t^(q i)*u i t))
    (hcard : Fintype.card ι=d) :
    ∃ H : ℂ→ℂ, ContinuousAt H 0 ∧
      (∀ᶠ t in 𝓝[≠] (0:ℂ), derivativeResultant (f t)=t^(clusterOrder q)*H t) ∧
      H 0=c^(d+(d-1))*(∏ i : ι, ∏ j∈univ.erase i,
          evalC0 0 (scaledDifferenceC0 (q i) (q j) (u i) (u j) (hc i) (hc j))) := by
  let G : C0 := constC0 (c^(d+(d-1))) *
    (∏ i : ι, ∏ j∈univ.erase i, scaledDifferenceC0 (q i) (q j) (u i) (u j) (hc i) (hc j))
  refine ⟨G.val,G.property,?_,?_⟩
  · filter_upwards [he] with t ht
    obtain ⟨hd,hl,hf,hroots,hinj⟩ := ht
    rw [full_root_resultant (fun i => t^(q i)*u i t) (f t) hf hinj hroots (hd.trans hcard.symm),hd,hl]
    have hdiff : (∏ i : ι,∏ j∈univ.erase i,(t^(q i)*u i t-t^(q j)*u j t)) =
        ∏ i : ι,∏ j∈univ.erase i,t^(min (q i) (q j))*evalC0 t (scaledDifferenceC0 (q i) (q j) (u i) (u j) (hc i) (hc j)) := by
      apply Finset.prod_congr rfl
      intro i hi
      apply Finset.prod_congr rfl
      intro j hj
      exact scaledDifference_identity (q i) (q j) (u i) (u j) (hc i) (hc j) t
    rw [hdiff]
    simp_rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]
    change _ = t^(clusterOrder q)*evalC0 t G
    unfold G
    simp only [map_mul,evalC0_const,map_prod]
    unfold clusterOrder
    ring
  · change evalC0 0 G = _
    unfold G
    simp only [map_mul,evalC0_const,map_prod]

theorem continuous_factor_value_at_zero (Q : ℂ[X]) (E : ℕ) (H : ℂ→ℂ)
    (hH : ContinuousAt H 0)
    (hf : ∀ᶠ t in 𝓝[≠] (0:ℂ), Q.eval t=t^E*H t)
    (hd : Q.natTrailingDegree=E) :
    Q.coeff E=H 0 := by
  have hdiv : (X:ℂ[X])^E∣Q := Polynomial.X_pow_dvd_iff.mpr (fun i hi =>
    Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by omega))
  obtain ⟨R,hR⟩ := hdiv
  have hc := Polynomial.coeff_X_pow_mul R E 0
  rw [zero_add] at hc
  rw [hR,hc,Polynomial.coeff_zero_eq_eval_zero]
  have hEq : (fun t : ℂ => R.eval t) =ᶠ[𝓝[≠] (0:ℂ)] H := by
    filter_upwards [hf,self_mem_nhdsWithin] with t ht ht'
    rw [hR,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X] at ht
    have htn : t≠0 := by exact ht'
    exact mul_left_cancel₀ (pow_ne_zero _ htn) ht
  have hRcont : ContinuousAt (fun t:ℂ=> R.eval t) 0 := R.continuous.continuousAt
  have hRt : Tendsto (fun t:ℂ => R.eval t) (𝓝[≠] (0:ℂ)) (𝓝 (R.eval 0)) := hRcont.tendsto.mono_left nhdsWithin_le_nhds
  have hHt : Tendsto H (𝓝[≠] (0:ℂ)) (𝓝 (H 0)) := hH.tendsto.mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique hRt (hHt.congr' hEq.symm)

end
end LaguerreDiscriminant
