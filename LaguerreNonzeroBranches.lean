module
public import LaguerreHermiteCorollary
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Filter Finset
open scoped Topology
noncomputable section

theorem biEval_contDiff (P:BiPoly) (L:ℕ) :
    ContDiff ℂ 1 (fun u:ℂ × ℂ => (P.map (Polynomial.evalRingHom (u.1^L))).eval u.2) := by
  simp only [biEval_support]
  apply ContDiff.sum
  intro e he
  apply ContDiff.sum
  intro r hr
  exact (contDiff_const.mul ((contDiff_fst.pow _).pow _)).mul (contDiff_snd.pow _)

theorem laguerre_nonzero_branch {m n j L:ℕ} (hn:0<n) (hL:0<L) (z:ℂ)
    (hz:z≠0) (hr:(laguerreT m n (-(j:ℂ)-n)).IsRoot z) :
    ∃ u:ℂ → ℂ, u 0=z ∧ DifferentiableAt ℂ u 0 ∧
      ∀ᶠ t in 𝓝 (0:ℂ), (laguerreT m n (t^L-j-n)).eval (u t)=0 := by
  let P := deformedWronskian m n j
  let p := laguerreT m n (-(j:ℂ)-n)
  let F : ℂ × ℂ → ℂ := fun v => (P.map (Polynomial.evalRingHom (v.1^L))).eval v.2
  have hc : ContDiff ℂ 1 F := biEval_contDiff P L
  have hF : ∀ x:ℂ,F (0,x)=p.eval x := by
    intro x
    unfold F P p
    rw [zero_pow (Nat.ne_of_gt hL),deformedWronskian_specialize_T,zero_sub]
  have hp : p≠0 := by
    intro h
    have hd := laguerreT_degree m n (-(j:ℂ)-n)
    change p.natDegree=_ at hd
    rw [h,Polynomial.natDegree_zero] at hd
    exact (Nat.ne_of_gt (Nat.mul_pos hn (by omega))) hd.symm
  have hm := laguerre_nonzero_roots_simple m n hn _ z hz hr
  have hd : p.derivative.eval z≠0 := by
    intro h
    have hlt := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).mpr ⟨hr,h⟩
    change p.rootMultiplicity z=1 at hm
    omega
  obtain ⟨u,hu,hud,he⟩ := simpleSlice_branch_differentiable F p z hc hF hr hd
  refine ⟨u,hu,hud,?_⟩
  filter_upwards [he] with t ht
  simpa only [F,P,deformedWronskian_specialize_T] using ht

def nonzeroRootFinset (p:ℂ[X]) : Finset ℂ :=
    (p.roots.filter (fun z=>z≠0)).toFinset

theorem nonzeroRootFinset_mem {p:ℂ[X]} (hp:p≠0) (z:ℂ) :
    z∈nonzeroRootFinset p ↔ p.IsRoot z ∧ z≠0 := by
  simp [nonzeroRootFinset,Polynomial.mem_roots hp]

theorem nonzeroRootFinset_card {p:ℂ[X]} (hp:p≠0)
    (hs:∀ z:ℂ,z≠0→p.IsRoot z→p.rootMultiplicity z=1) :
    (nonzeroRootFinset p).card+p.rootMultiplicity 0=p.natDegree := by
  classical
  let s := p.roots.filter (fun z=>z≠0)
  have hn : s.Nodup := by
    apply Multiset.nodup_iff_count_le_one.mpr
    intro z
    unfold s
    rw [Multiset.count_filter]
    by_cases hz:z=0
    · simp [hz]
    · rw [if_pos hz,Polynomial.count_roots]
      by_cases hr:p.IsRoot z
      · rw [hs z hz hr]
      · rw [Polynomial.rootMultiplicity_eq_zero hr]
        omega
  have hsplit := congrArg Multiset.card (Multiset.filter_add_not (fun z:ℂ=>z≠0) p.roots)
  simp only [Multiset.card_add,not_not] at hsplit
  rw [Multiset.filter_eq',Multiset.card_replicate,Polynomial.count_roots] at hsplit
  rw [←(IsAlgClosed.splits p).natDegree_eq_card_roots] at hsplit
  unfold nonzeroRootFinset
  rw [Multiset.toFinset_card_of_nodup hn]
  exact hsplit

theorem root_family_exhausts {ι:Type*} [Fintype ι] (p:ℂ[X]) (v:ι→ℂ)
    (hp:p≠0) (he:∀ i,p.IsRoot (v i)) (hi:Function.Injective v)
    (hc:Fintype.card ι=p.natDegree) :
    ∀ z:ℂ,p.IsRoot z→∃ i,z=v i := by
  classical
  let S := Finset.univ.image v
  have hS : S.card=p.natDegree := by
    rw [show S.card=Fintype.card ι by unfold S;rw [Finset.card_image_of_injective _ hi];simp,hc]
  have hsub : S⊆p.roots.toFinset := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (he i))
  have hcard : p.roots.toFinset.card≤S.card := by
    rw [hS]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
  have hsame := Finset.eq_of_subset_of_card_le hsub hcard
  intro z hz
  have hz' : z∈S := by rw [hsame];exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hz)
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hz'
  exact ⟨i,hi.symm⟩

/-- Simultaneous indexed branches for every root including the complete
nonzero remainder. At small nonzero parameter all branches exist,
are disjoint, and exhaust the roots of the actual determinant. -/
def actualAllBranches (m n j J N:ℕ) : Prop :=
    ∃ (S : Fin (min J N)→Finset ℂ) (L:ℕ)
      (v : (Σ k,(S k:Type))→ℂ→ℂ)
      (u : nonzeroRootFinset (laguerreT m n (-(j:ℂ)-n))→ℂ→ℂ),
      0<L ∧ (∀ k,(S k).card=edgeWidth J N (k.val+1)) ∧
      (∀ k : Fin (min J N), edgeWidth J N (k.val+1)∣L) ∧
      (∀ i : (Σ k,(S k:Type)), v i 0=i.2 ∧ ContinuousAt (v i) 0 ∧
        (i.2:ℂ)≠0 ∧ edgePrevCoeff m n j J N i.1*(i.2:ℂ)^(edgeWidth J N (i.1.val+1))+
          edgeNextCoeff m n j J N i.1=0) ∧
      (∀ z, u z 0=z ∧ DifferentiableAt ℂ (u z) 0) ∧
      (∀ᶠ t in 𝓝[≠] (0:ℂ),
        let F := laguerreT m n (t^L-j-n)
        let w : (Σ k,(S k:Type)) ⊕ nonzeroRootFinset (laguerreT m n (-(j:ℂ)-n)) → ℂ :=
          Sum.elim (fun i=>t^(L/edgeWidth J N (i.1.val+1))*v i t) (fun z=>u z t)
        (∀ i,F.IsRoot (w i)) ∧ Function.Injective w ∧
        (∀ x:ℂ,F.IsRoot x→∃ i,x=w i))

theorem actual_all_branches {m n j J N:ℕ} (hn:0<n)
    (hg:actualOriginGroups m n j J N)
    (hm:(laguerreT m n (-(j:ℂ)-n)).rootMultiplicity 0=J*N) :
    actualAllBranches m n j J N := by
  classical
  obtain ⟨S,L,v,hL,hcard,hdvd,htot,hdata,hevent⟩ := hg
  let p := laguerreT m n (-(j:ℂ)-n)
  let I := Σ k,(S k:Type)
  let R := nonzeroRootFinset p
  let q : I→ℕ := fun i=>L/edgeWidth J N (i.1.val+1)
  have hp : p≠0 := by
    intro h
    have hd:=laguerreT_degree m n (-(j:ℂ)-n)
    change p.natDegree=_ at hd
    rw [h,Polynomial.natDegree_zero] at hd
    exact (Nat.ne_of_gt (Nat.mul_pos hn (by omega))) hd.symm
  have hR (z:R) : p.IsRoot z ∧ (z:ℂ)≠0 := (nonzeroRootFinset_mem hp z).mp z.property
  have hbranch (z:R) := laguerre_nonzero_branch hn hL z (hR z).2 (hR z).1
  choose u hu hud he using hbranch
  have hq (i:I) : 0<q i := by
    have hh := Nat.div_mul_cancel (hdvd i.1)
    change q i*edgeWidth J N (i.1.val+1)=L at hh
    by_contra h
    have hz : q i=0 := by omega
    rw [hz,zero_mul] at hh
    omega
  have hvo (i:I) : (0:ℂ)^(q i)*v i 0=0 := by simp [zero_pow (Nat.ne_of_gt (hq i))]
  have hvc (i:I) : ContinuousAt (fun t:ℂ=>t^(q i)*v i t) 0 :=
    (continuousAt_id.pow _).mul (hdata i).2.1
  have huv : ∀ᶠ t in 𝓝 (0:ℂ),∀ i:I,∀ z:R,t^(q i)*v i t≠u z t := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro z
    have hh : (0:ℂ)^(q i)*v i 0-u z 0≠0 := by rw [hvo,hu,zero_sub];exact neg_ne_zero.mpr (hR z).2
    exact ((hvc i).sub (hud z).continuousAt).eventually_ne hh |>.mono (fun t ht=>sub_ne_zero.mp ht)
  have hinj : Function.Injective (fun z:R=>u z 0) := by
    intro x y h
    apply Subtype.ext
    simpa only [hu] using h
  have hdu := finite_branches_distinct u (fun z=>(hud z).continuousAt) hinj
  have htot' : Fintype.card (I ⊕ R)=n*(m+1) := by
    rw [Fintype.card_sum]
    have hrc := nonzeroRootFinset_card hp (fun z hz hr=>laguerre_nonzero_roots_simple m n hn _ z hz hr)
    change R.card+p.rootMultiplicity 0=p.natDegree at hrc
    rw [show p.rootMultiplicity 0=J*N from hm,show p.natDegree=n*(m+1) from laguerreT_degree _ _ _] at hrc
    rw [htot,Fintype.card_coe]
    omega
  refine ⟨S,L,v,u,hL,hcard,hdvd,hdata,fun z=>⟨hu z,hud z⟩,?_⟩
  filter_upwards [hevent,(Filter.eventually_all.mpr he).filter_mono nhdsWithin_le_nhds,
    hdu.filter_mono nhdsWithin_le_nhds,huv.filter_mono nhdsWithin_le_nhds] with t ht hrt hdt hct
  let f := laguerreT m n (t^L-j-n)
  let w : I ⊕ R→ℂ := Sum.elim (fun i=>t^(q i)*v i t) (fun z=>u z t)
  change (∀ i,f.IsRoot (w i)) ∧ Function.Injective w ∧ _
  have hfdeg : f.natDegree=n*(m+1) := laguerreT_degree _ _ _
  have hf : f≠0 := by
    intro h;rw [h,Polynomial.natDegree_zero] at hfdeg
    exact (Nat.ne_of_gt (Nat.mul_pos hn (by omega))) hfdeg.symm
  have hroots (i:I ⊕ R) : f.IsRoot (w i) := by
    cases i with
    | inl i => exact ht.1 i
    | inr z => exact hrt z
  have hwi : Function.Injective w := by
    intro i j h
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (ht.2 h)
      | inr z => exact False.elim (hct i z h)
    | inr z =>
      cases j with
      | inl i => exact False.elim (hct i z h.symm)
      | inr y => exact congrArg Sum.inr (hdt h)
  refine ⟨hroots,hwi,?_⟩
  exact root_family_exhausts f w hf hroots hwi (htot'.trans hfdeg.symm)

theorem firstRegime_all_branches {m n j:ℕ} (hn:0<n) (hj:j≤m+1) : actualAllBranches m n j j n :=
  actual_all_branches hn (actual_firstRegime_groups hj) (laguerreT_origin_multiplicity hj)

theorem secondRegime_all_branches {m n j:ℕ} (hn:0<n) (hj1:m+1<j) (hj2:j≤m+n+1) : actualAllBranches m n j (m+n+1-j) (m+1) :=
  actual_all_branches hn (actual_secondRegime_groups hn hj1 hj2)
    (secondRegime_origin_multiplicity hn hj1 hj2)

end
end LaguerreDiscriminant
