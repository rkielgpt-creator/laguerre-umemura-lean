module
public import LaguerreRayError
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem continuous_eval_C0 (p:C0[X]) :
    ContinuousAt (fun x : ℂ × ℂ => (p.map (evalC0 x.1)).eval x.2) (0,0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add,Polynomial.eval_add]
    exact hp.add hq
  | monomial n a =>
    simp only [Polynomial.map_monomial,Polynomial.eval_monomial]
    change ContinuousAt (fun x : ℂ × ℂ =>a.val x.1*x.2^n) (0,0)
    have h₁ : ContinuousAt (fun x : ℂ × ℂ => a.val x.1) (0,0) := by
      exact (show ContinuousAt a.val ((0:ℂ),(0:ℂ)).1 from a.property).comp
        (show ContinuousAt Prod.fst ((0:ℂ),(0:ℂ)) from continuousAt_fst)
    exact h₁.mul (continuousAt_snd.pow _)

/-- A cluster of the full known multiplicity of the zero at the central
parameter exhausts all nearby roots tending to zero. -/
theorem complete_local_cluster {ι:Type*} [Fintype ι] (F:C0[X]) (q:ι→ℕ)
    (u:ι→ℂ→ℂ) (hc:∀ i,ContinuousAt (u i) 0) (hq:∀ i,0<q i)
    (hf0:F.map (evalC0 0)≠0)
    (hm:(F.map (evalC0 0)).rootMultiplicity 0=Fintype.card ι)
    (he:∀ᶠ t in 𝓝[≠] (0:ℂ),
      (∀ i,(F.map (evalC0 t)).eval (t^(q i)*u i t)=0) ∧
      Function.Injective (fun i=>t^(q i)*u i t)) :
    ∃ r:ℝ, 0<r ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ),
      (∀ i,‖t^(q i)*u i t‖<r) ∧
      (∀ x:ℂ, ‖x‖<r → (F.map (evalC0 t)).eval x=0 →
        ∃ i, x=t^(q i)*u i t) := by
  classical
  let z : ι→C0 := fun i=>scaledRootC0 (q i) (u i) (hc i)
  let p : C0[X] := ∏ i:ι,(X-Polynomial.C (z i))
  let g := F /ₘ p
  let f0 := F.map (evalC0 0)
  let g0 := g.map (evalC0 0)
  have hp : p.Monic := Polynomial.monic_prod_X_sub_C _ _
  have hz0 (i:ι) : evalC0 0 (z i)=0 := by
    change (0:ℂ)^(q i)*u i 0=0
    simp [zero_pow (Nat.ne_of_gt (hq i))]
  have hp0 : p.map (evalC0 0)=(X:ℂ[X])^(Fintype.card ι) := by
    unfold p
    simp [Polynomial.map_prod,hz0,Finset.prod_const]
  have hgm0 : g0=f0 /ₘ (X:ℂ[X])^(Fintype.card ι) := by
    unfold g0 f0 g
    rw [Polynomial.map_divByMonic _ hp,hp0]
  have hdiv : (X:ℂ[X])^(Fintype.card ι)∣f0 := by
    change _∣F.map (evalC0 0)
    rw [←hm]
    simpa using Polynomial.pow_rootMultiplicity_dvd (F.map (evalC0 0)) 0
  have hfac0 : f0=(X:ℂ[X])^(Fintype.card ι)*g0 := by
    have h := Polynomial.modByMonic_add_div f0 ((X:ℂ[X])^(Fintype.card ι))
    rw [(Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X.pow _)).mpr hdiv,zero_add,←hgm0] at h
    exact h.symm
  have hg0 : g0≠0 := by
    change f0≠0 at hf0
    intro h
    rw [hfac0,h,mul_zero] at hf0
    exact hf0 rfl
  have hgm : g0.rootMultiplicity 0=0 := by
    change f0.rootMultiplicity 0=Fintype.card ι at hm
    have h := congrArg (Polynomial.rootMultiplicity 0) hfac0
    rw [hm,mul_comm,←sub_zero (X:ℂ[X]),←Polynomial.C_0,Polynomial.rootMultiplicity_mul_X_sub_C_pow hg0] at h
    omega
  have hgval : g0.eval 0≠0 := by
    intro he
    exact hg0 ((Polynomial.rootMultiplicity_eq_zero_iff.mp hgm) he)
  have hcont := continuous_eval_C0 g
  have hne := hcont.eventually_ne (show (g.map (evalC0 0)).eval 0≠0 from hgval)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hne
  have hnorms (i:ι) : ∀ᶠ t in 𝓝[≠] (0:ℂ), ‖t^(q i)*u i t‖<r := by
    have hcont' : ContinuousAt (fun t:ℂ=>t^(q i)*u i t) 0 := (continuousAt_id.pow _).mul (hc i)
    have hzero : (0:ℂ)^(q i)*u i 0=0 := by simp [zero_pow (Nat.ne_of_gt (hq i))]
    have hlim : Tendsto (fun t:ℂ=>t^(q i)*u i t) (𝓝 (0:ℂ)) (𝓝 (0:ℂ)) := by
      simpa [hzero] using hcont'.tendsto
    have hball' := hlim.eventually (Metric.ball_mem_nhds (0:ℂ) hr)
    exact (hball'.mono (fun t ht=>by simpa [Metric.mem_ball,dist_zero_right] using ht)).filter_mono nhdsWithin_le_nhds
  have hts : ∀ᶠ t in 𝓝[≠] (0:ℂ), ‖t‖<r :=
    (show ∀ᶠ t in 𝓝 (0:ℂ), ‖t‖<r from by
      have hb : ∀ᶠ t in 𝓝 (0:ℂ), t∈Metric.ball 0 r := Metric.ball_mem_nhds 0 hr
      exact hb.mono (fun t ht=>by simpa [Metric.mem_ball,dist_zero_right] using ht)).filter_mono nhdsWithin_le_nhds
  refine ⟨r,hr,?_⟩
  filter_upwards [he,hts,Filter.eventually_all.mpr hnorms] with t ht htr hu
  refine ⟨hu,?_⟩
  intro x hxr hroot
  let pt : ℂ[X] := ∏ i:ι,(X-Polynomial.C (t^(q i)*u i t))
  have hpm : p.map (evalC0 t)=pt := by
    unfold p pt
    simp [Polynomial.map_prod,z,scaledRootC0,evalC0]
  have hgt : g.map (evalC0 t)=F.map (evalC0 t) /ₘ pt := by
    unfold g
    rw [Polynomial.map_divByMonic _ hp,hpm]
  have hfac : F.map (evalC0 t)=pt*(g.map (evalC0 t)) := by
    rw [hgt]
    exact cluster_factorization _ _ ht.2 ht.1
  have hballx : dist (t,x) ((0:ℂ),(0:ℂ))<r := by
    rw [dist_eq_norm,Prod.norm_def]
    simp only [Prod.fst_sub,Prod.snd_sub,Prod.fst_zero,Prod.snd_zero,sub_zero]
    exact max_lt htr hxr
  have hgx := hball hballx
  rw [hfac,Polynomial.eval_mul] at hroot
  have hrt : pt.eval x=0 := (mul_eq_zero.mp hroot).resolve_right hgx
  unfold pt at hrt
  rw [Polynomial.eval_prod] at hrt
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hrt
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hrt
  exact ⟨i,sub_eq_zero.mp hi⟩

/-- The actual origin groups exhaust every zero in a fixed neighborhood. -/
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

theorem actual_groups_complete {m n j J N:ℕ} (hn:0<n)
    (hg:actualOriginGroups m n j J N)
    (hm:(laguerreT m n (-(j:ℂ)-n)).rootMultiplicity 0=J*N) :
    completeOriginGroups m n j J N := by
  classical
  obtain ⟨S,L,v,hL,hcard,hdvd,htot,hdata,hevent⟩ := hg
  let I := Σ k,(S k:Type)
  let H : Fin (min J N)→ℕ := fun k=>edgeWidth J N (k.val+1)
  let q : I→ℕ := fun i=>L/H i.1
  let F := liftParameter (deformedWronskian m n 0) L (j:ℂ)
  have hspec (t:ℂ) : F.map (evalC0 t)=laguerreT m n (t^L-j-n) := by
    unfold F
    rw [liftParameter_specialize,deformedWronskian_specialize_T]
    rw [show (t^L-(j:ℂ))-(0:ℕ)-n=t^L-j-n by norm_num]
  have hspec0 : F.map (evalC0 0)=laguerreT m n (-(j:ℂ)-n) := by
    rw [hspec,zero_pow (Nat.ne_of_gt hL),zero_sub]
  have hf0 : F.map (evalC0 0)≠0 := by
    rw [hspec0]
    intro h
    have hd := laguerreT_degree m n (-(j:ℂ)-n)
    rw [h,Polynomial.natDegree_zero] at hd
    exact (Nat.ne_of_gt (Nat.mul_pos hn (by omega))) hd.symm
  have hq (i:I) : 0<q i := by
    have hh := Nat.div_mul_cancel (hdvd i.1)
    change q i*H i.1=L at hh
    by_contra h
    have hz : q i=0 := by omega
    rw [hz,zero_mul] at hh
    omega
  have hme : (F.map (evalC0 0)).rootMultiplicity 0=Fintype.card I := by rw [hspec0,hm,htot]
  have he : ∀ᶠ t in 𝓝[≠] (0:ℂ),
      (∀ i:I,(F.map (evalC0 t)).eval (t^(q i)*v i t)=0) ∧
      Function.Injective (fun i:I=>t^(q i)*v i t) := by
    filter_upwards [hevent] with t ht
    simpa only [hspec,q,H] using ht
  obtain ⟨r,hr,hroots⟩ := complete_local_cluster F q v (fun i=>(hdata i).2.1) hq hf0 hme he
  refine ⟨S,L,v,r,hL,hr,hcard,hdvd,htot,hdata,?_⟩
  filter_upwards [hevent,hroots] with t ht hu
  refine ⟨fun i=>⟨hu.1 i,ht.1 i⟩,ht.2,?_⟩
  intro x hx hroot
  exact hu.2 x hx (by simpa only [hspec] using hroot)

theorem firstRegime_complete_groups {m n j:ℕ} (hn:0<n) (hj:j≤m+1) :
    completeOriginGroups m n j j n :=
  actual_groups_complete hn (actual_firstRegime_groups hj) (laguerreT_origin_multiplicity hj)

theorem secondRegime_complete_groups {m n j:ℕ} (hn:0<n) (hj1:m+1<j) (hj2:j≤m+n+1) :
    completeOriginGroups m n j (m+n+1-j) (m+1) :=
  actual_groups_complete hn (actual_secondRegime_groups hn hj1 hj2)
    (secondRegime_origin_multiplicity hn hj1 hj2)

end
end LaguerreDiscriminant
