module
public import LaguerreResidualVanish
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Filter Finset
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem laguerre_exceptional_simple_of_groups {m n j J N:ℕ} (hn:0<n) (hj:0<j) (hj2:j≤m+n)
    (hg:actualOriginGroups m n j J N)
    (hOrder:exceptionalOrder m n j=localOrderNat J N)
    (hcluster:(laguerreT m n (-(j:ℂ)-n)).rootMultiplicity 0=J*N)
    (z:ℂ) (hz:z≠0) (hr:(laguerreT m n (-(j:ℂ)-n)).IsRoot z) :
    (laguerreT m n (-(j:ℂ)-n)).rootMultiplicity z=1 := by
  classical
  obtain ⟨S,L,v,hL,hcard,hdvd,htot,hdata,hevent⟩ := hg
  let I := Σ k,(S k:Type)
  let H : Fin (min J N)→ℕ := fun k=>edgeWidth J N (k.val+1)
  let q : I→ℕ := fun i=>L/H i.1
  let D := laguerreResultantBi m n
  let F := liftParameter (deformedWronskian m n 0) L (j:ℂ)
  let P := D.comp (X^L+Polynomial.C (-(j:ℂ)))
  let d := n*(m+1)
  let f := laguerreT m n (-(j:ℂ)-n)
  have hfdeg : f.natDegree=d := laguerreT_degree m n _
  have hd : 0<d := Nat.mul_pos hn (by omega)
  have hf : f≠0 := by intro h; rw [h,Polynomial.natDegree_zero] at hfdeg; omega
  have hpos := (Polynomial.rootMultiplicity_pos hf).mpr hr
  by_contra hnot
  change f.rootMultiplicity z≠1 at hnot
  have hlt : 1<f.rootMultiplicity z := by omega
  have hder := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hf).mp hlt
  have hspec (t:ℂ) : F.map (evalC0 t)=laguerreT m n (t^L-j-n) := by
    unfold F
    rw [liftParameter_specialize,deformedWronskian_specialize_T]
    rw [show (t^L-(j:ℂ))-(0:ℕ)-n=t^L-j-n by norm_num]
  have hspec0 : F.map (evalC0 0)=f := by rw [hspec,zero_pow (Nat.ne_of_gt hL),zero_sub]
  have hdeg (t:ℂ) : (F.map (evalC0 t)).natDegree=d := by rw [hspec,laguerreT_degree]
  have hnonzero (t:ℂ) : F.map (evalC0 t)≠0 := by intro h; have hh:=hdeg t; rw [h,Polynomial.natDegree_zero] at hh; omega
  have he : ∀ᶠ t in 𝓝[≠] (0:ℂ), (F.map (evalC0 t)).natDegree=d ∧ F.map (evalC0 t)≠0 ∧
      (∀ i,(F.map (evalC0 t)).eval (t^(q i)*v i t)=0) ∧ Function.Injective (fun i=>t^(q i)*v i t) := by
    filter_upwards [hevent] with t ht
    exact ⟨hdeg t,hnonzero t,by simpa [hspec,q,H] using ht.1,ht.2⟩
  have hqpos (k:Fin (min J N)) : 0<H k := edgeWidth_pos
    (by have := k.isLt;omega) (by have := k.isLt;omega)
  have hq' (i:I) : 0<q i := by
    have hh := Nat.div_mul_cancel (hdvd i.1)
    change q i*H i.1=L at hh
    by_contra h
    have hzero : q i=0 := by omega
    rw [hzero,zero_mul] at hh
    omega
  have hdiv : (X:ℂ[X])^(Fintype.card I)∣ F.map (evalC0 0) := by
    rw [hspec0,htot,←hcluster]
    simpa using Polynomial.pow_rootMultiplicity_dvd f 0
  obtain ⟨G,hGc,hG0,hG⟩ := cluster_resultant_continuous_factor_vanish F d q v
    (fun i=>(hdata i).2.1) hq' (hdeg 0) (hnonzero 0) hdiv z hz
    (by rw [hspec0]; exact hder.1) (by rw [hspec0];exact hder.2) he
  have hval (t:ℂ) : evalC0 t (F.resultant F.derivative d (d-1))=P.eval t := by
    rw [←Polynomial.resultant_map_map,←Polynomial.derivative_map,hspec]
    unfold P D
    rw [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
      show t^L+-(j:ℂ)=t^L-j by ring,laguerreResultantBi_eval]
    unfold derivativeResultant
    rw [laguerreT_degree]
  have hfact : ∀ᶠ t in 𝓝[≠] (0:ℂ), P.eval t=t^(clusterOrder q)*G t :=
    hG.mono (fun t ht=>by simpa only [hval] using ht)
  have hnD : D≠0 := laguerreResultantBi_ne_zero m n hn
  have hP := ramified_shift_order D (-(j:ℂ)) L hL hnD
  have hHanti : Antitone H := by
    intro k l hk
    unfold H edgeWidth
    have hh : k.val≤l.val := hk
    omega
  have hcalc := sigma_clusterOrder H S hcard hqpos hHanti hdvd hL
  change clusterOrder q=L*localOrderNat J N at hcalc
  have hP_eq : P.rootMultiplicity 0=L*D.rootMultiplicity (-(j:ℂ)) := hP.1
  have hD_eq : D.rootMultiplicity (-(j:ℂ))=localOrderNat J N :=
    (laguerreResultant_exact_order hn hj hj2).trans hOrder
  have hdegree : P.natTrailingDegree=clusterOrder q := by
    rw [←Polynomial.rootMultiplicity_eq_natTrailingDegree',hP_eq,hD_eq,hcalc]
  have hcoef := continuous_factor_value_at_zero P (clusterOrder q) G hGc hfact hdegree
  rw [hG0,←hdegree] at hcoef
  exact (Polynomial.coeff_natTrailingDegree_ne_zero.mpr hP.2) hcoef

theorem laguerre_exceptional_nonzero_simple {m n j:ℕ} (hn:0<n) (hj:0<j) (hj2:j≤m+n)
    (z:ℂ) (hz:z≠0) (hr:(laguerreT m n (-(j:ℂ)-n)).IsRoot z) :
    (laguerreT m n (-(j:ℂ)-n)).rootMultiplicity z=1 := by
  by_cases h:j≤m+1
  · exact laguerre_exceptional_simple_of_groups hn hj hj2 (actual_firstRegime_groups h)
      (by simp [exceptionalOrder,h]) (laguerreT_origin_multiplicity h) z hz hr
  · have h1 : m+1<j := by omega
    have h2 : j≤m+n+1 := by omega
    exact laguerre_exceptional_simple_of_groups hn hj hj2 (actual_secondRegime_groups hn h1 h2)
      (by simp [exceptionalOrder,h]) (secondRegime_origin_multiplicity hn h1 h2) z hz hr

end
end LaguerreDiscriminant
