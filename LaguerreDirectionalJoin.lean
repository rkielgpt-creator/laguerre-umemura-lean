module
public import LaguerreRealRays
public import LaguerreNonzeroBranches

@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Filter Finset Asymptotics
open scoped Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- Theorem 1.2 in one joint assertion: every normalized h-th-root
label, explicit radial constants, common uniform error, all actual
roots distinct and exhausted, and the nonzero remainder. -/
def actualDirectionalJoin (m n j J N:ℕ) (kSign:Fin (min J N)→ℕ) (σ:ℂ) : Prop :=
  ∃ (S:Fin (min J N)→Finset ℂ) (ρ:Fin (min J N)→ℝ) (C r:ℝ)
    (z:(Σ k,(S k:Type))→ℝ→ℂ)
    (u:nonzeroRootFinset (laguerreT m n (-(j:ℂ)-n))→ℝ→ℂ),
    0<C ∧ 0<r ∧
    (∀ k:Fin (min J N),
      (S k).card=edgeWidth J N (k.val+1) ∧
      (∀ w:ℂ,w∈S k ↔ w^(edgeWidth J N (k.val+1))=σ*(-1:ℂ)^(kSign k)) ∧
      0<ρ k ∧
      -(edgeNextCoeff m n j J N k/edgePrevCoeff m n j J N k)=
        (-1:ℂ)^(kSign k)*((ρ k:ℝ):ℂ)^(edgeWidth J N (k.val+1)) ∧
      ρ k=‖edgeNextCoeff m n j J N k/edgePrevCoeff m n j J N k‖^
        (1/(edgeWidth J N (k.val+1):ℝ))) ∧
    Fintype.card (Σ k,(S k:Type))=J*N ∧
    Fintype.card ((Σ k,(S k:Type)) ⊕ nonzeroRootFinset (laguerreT m n (-(j:ℂ)-n)))=n*(m+1) ∧
    (∀ i,Tendsto (z i) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ))) ∧
    (∀ a,Tendsto (u a) (𝓝[>] (0:ℝ)) (𝓝 (a:ℂ))) ∧
    (∀ᶠ (ε:ℝ) in 𝓝[>] (0:ℝ),
      let F:=laguerreT m n (σ*(ε:ℂ)-j-n)
      let w:(Σ k,(S k:Type)) ⊕ nonzeroRootFinset (laguerreT m n (-(j:ℂ)-n))→ℂ:=
        Sum.elim (fun i=>z i ε) (fun a=>u a ε)
      (∀ i,‖z i ε‖<r ∧
        ‖z i ε-((ρ i.1:ℝ):ℂ)*((ε^(1/(edgeWidth J N (i.1.val+1):ℝ)):ℝ):ℂ)*i.2‖
          ≤ C*ε^(2/(edgeWidth J N (i.1.val+1):ℝ))) ∧
      (∀ a,r<‖u a ε‖) ∧
      (∀ i,F.IsRoot (w i)) ∧ Function.Injective w ∧ F.roots.Nodup ∧
      (∀ x:ℂ,F.IsRoot x→∃ i,x=w i) ∧
      (∀ x:ℂ,‖x‖<r→F.IsRoot x→∃ i,x=z i ε))

/-- The finite normalized label set is exactly the set of all solutions
of w^h=c, not just h supplied witnesses. -/
theorem full_direction_set (h:ℕ)(hh:0<h)(c:ℂ)(hc:c≠0):
    ∃ S:Finset ℂ,S.card=h ∧ (∀ w:ℂ,w∈S↔w^h=c) := by
  classical
  obtain ⟨S,hS,hroot⟩:=binomial_rootset 1 (-c) h one_ne_zero (neg_ne_zero.mpr hc) hh
  let p:ℂ[X]:=X^h-Polynomial.C c
  have hp:p≠0:=X_pow_sub_C_ne_zero hh _
  have hd:p.natDegree=h:=natDegree_X_pow_sub_C _
  have hroot' (w:ℂ):p.IsRoot w↔w^h=c:=by
    simp [Polynomial.IsRoot,p,Polynomial.eval_sub,Polynomial.eval_pow,sub_eq_zero]
  have he (w:S):p.IsRoot (w:ℂ):=by
    apply (hroot' _).mpr
    have hs:(w:ℂ)^h-c=0:=by simpa [sub_eq_add_neg] using (hroot w w.property).2
    exact sub_eq_zero.mp hs
  have hcard:Fintype.card S=p.natDegree:=by rw [Fintype.card_coe,hS,hd]
  have exh:=root_family_exhausts p (fun w:S=>(w:ℂ)) hp he
    (fun a b h=>Subtype.ext h) hcard
  refine ⟨S,hS,?_⟩
  intro w;constructor
  · intro hw
    exact (hroot' w).mp (he ⟨w,hw⟩)
  · intro hw
    obtain ⟨i,hi⟩:=exh w ((hroot' w).mpr hw)
    rw [hi]
    exact i.property

/-- A common positive real ramification is exactly the individual
positive real h-th root when h divides L. -/
theorem realRamify_div_pow {L h:ℕ}(hL:0<L)(hh:0<h)(hd:h∣L)
    {ε:ℝ}(he:0≤ε):
    realRamify L ε^(L/h)=realRamify h ε:=by
  unfold realRamify
  rw [← Complex.ofReal_pow,← Real.rpow_mul_natCast he]
  congr 2
  have hL':(L:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hL)
  have hh':(h:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hh)
  have hmul:((L/h:ℕ):ℝ)*(h:ℝ)=(L:ℝ):=by exact_mod_cast Nat.div_mul_cancel hd
  field_simp [hL',hh']
  linarith

theorem realRamify_tendsto_punctured {L:ℕ}(hL:0<L):
    Tendsto (realRamify L) (𝓝[>] (0:ℝ)) (𝓝[≠] (0:ℂ)):=by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨realRamify_tendsto hL,?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp:0<ε:=hε
  have he:realRamify L ε≠0:=by
    intro h
    have hpow:=realRamify_pow hL hp.le
    rw [h,zero_pow (Nat.ne_of_gt hL)] at hpow
    exact (ne_of_gt hp) (by exact_mod_cast hpow.symm)
  simpa using he

/-- Uniform radius below every member of a finite positive family,
also valid when the family is empty. -/
private theorem finite_positive_radius {ι:Type*}[Fintype ι]
    (f:ι→ℝ)(hf:∀ i,0<f i):∃ r:ℝ,0<r ∧ ∀ i,r<f i:=by
  classical
  let d:ℝ:=1+∑ i,(f i)⁻¹
  have hd:0<d:=by
    unfold d
    have h:0≤∑ i,(f i)⁻¹:=Finset.sum_nonneg (fun i _=>inv_nonneg.mpr (hf i).le)
    linarith
  refine ⟨d⁻¹,inv_pos.mpr hd,?_⟩
  intro i
  have h:=single_le_sum (fun j _=>inv_nonneg.mpr (hf j).le) (mem_univ i)
  have hh:(f i)⁻¹<d:=by unfold d; linarith
  have hcmp: d⁻¹ < ((f i)⁻¹)⁻¹:=(inv_lt_inv₀ hd (inv_pos.mpr (hf i))).2 hh
  simpa using hcmp

/-- A degree-sized injective family of actual roots has no hidden
multiplicity; the polynomial root multiset is itself repetition-free. -/
theorem root_family_no_multiplicity {ι:Type*}[Fintype ι](p:ℂ[X])(w:ι→ℂ)
    (hp:p≠0)(he:∀ i,p.IsRoot (w i))(hi:Function.Injective w)
    (hc:Fintype.card ι=p.natDegree):p.roots.Nodup:=by
  classical
  let S:=Finset.univ.image w
  have hS:S.card=p.natDegree:=by
    unfold S
    rw [Finset.card_image_of_injective _ hi,Finset.card_univ,hc]
  have hsub:S⊆p.roots.toFinset:=by
    intro z hz
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr (he i))
  have hle:=Finset.card_le_card hsub
  rw [hS] at hle
  have hd:(p.roots).card=p.natDegree:=(IsAlgClosed.splits p).natDegree_eq_card_roots.symm
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  exact le_antisymm (Multiset.toFinset_card_le _) (by rw [hd];exact hle)

/-- Join differentiable directional branch witnesses to the already
proved exact origin multiplicity, nonzero simple-root branches and
root-family exhaustion. Distinctness is proved before real substitution,
using the actual common ramified integer valuation scales. -/
theorem actual_directional_join {m n j J N:ℕ}(hn:0<n)
    (kSign:Fin (min J N)→ℕ) (σ:ℂ) (hσ:σ≠0)
    (hm:(laguerreT m n (-(j:ℂ)-n)).rootMultiplicity 0=J*N)
    (hb:∀ k:Fin (min J N),normalizedLaguerreRay_differentiable m n j J N (k.val+1) (kSign k)):
    actualDirectionalJoin m n j J N kSign σ:=by
  classical
  let K:=Fin (min J N)
  let H:K→ℕ:=fun k=>edgeWidth J N (k.val+1)
  let p:=laguerreT m n (-(j:ℂ)-n)
  let R:=nonzeroRootFinset p
  have hH(k:K):0<H k:=edgeWidth_pos (by have :=k.isLt;omega) (by have :=k.isLt;omega)
  have hSign(k:K):σ*(-1:ℂ)^(kSign k)≠0:=mul_ne_zero hσ (pow_ne_zero _ (by norm_num))
  have hlabels(k:K):=full_direction_set (H k) (hH k) _ (hSign k)
  choose S hcard hS using hlabels
  let I:=Σ k:K,(S k:Type)
  have hb'(k:K):=hb k
  unfold normalizedLaguerreRay_differentiable at hb'
  choose ρ hρ hcoeff hbranch using hb'
  have hcoef(k:K):
      -(edgeNextCoeff m n j J N k/edgePrevCoeff m n j J N k)=
        (-1:ℂ)^(kSign k)*((ρ k:ℝ):ℂ)^(H k):=by
    rw [← neg_div]
    simpa only [edgeNextCoeff,edgePrevCoeff,H,Nat.add_sub_cancel] using hcoeff k
  have hρexact(k:K):
      ρ k=‖edgeNextCoeff m n j J N k/edgePrevCoeff m n j J N k‖^(1/(H k:ℝ)):=by
    have he:=congrArg norm (hcoef k)
    have he':‖edgeNextCoeff m n j J N k/edgePrevCoeff m n j J N k‖=(ρ k)^(H k):=by
      simpa [norm_neg,norm_mul,norm_pow,Complex.norm_of_nonneg (hρ k).le,abs_of_pos (hρ k)] using he
    rw [he',one_div,Real.pow_rpow_inv_natCast (hρ k).le (hH k).ne']
  have hw (i:I):(i.2:ℂ)≠0:=by
    intro hzero
    have he:((i.2:ℂ)^(H i.1))=σ*(-1:ℂ)^(kSign i.1):=(hS i.1 i.2).mp i.2.property
    rw [hzero,zero_pow (Nat.ne_of_gt (hH i.1))] at he
    exact hSign i.1 he.symm
  have hbi(i:I):=hbranch i.1 σ (i.2:ℂ) hσ ((hS i.1 i.2).mp i.2.property)
  choose v hv hvd he using hbi
  obtain ⟨L,hL,hdvd⟩:=commonParameter J N
  let q:I→ℕ:=fun i=>L/H i.1
  have hqmul(i:I):q i*H i.1=L:=Nat.div_mul_cancel (hdvd i.1)
  have hq(i:I):0<q i:=by
    by_contra h
    have hz:q i=0:=by omega
    have hm:=hqmul i
    rw [hz,zero_mul] at hm
    omega
  let V:I→ℂ→ℂ:=fun i t=>((ρ i.1:ℝ):ℂ)*v i (t^(q i))
  let Z:I→ℂ→ℂ:=fun i t=>t^(q i)*V i t
  have hV0(i:I):V i 0=((ρ i.1:ℝ):ℂ)*i.2:=by
    unfold V
    rw [zero_pow (Nat.ne_of_gt (hq i)),hv i]
  have hVc(i:I):ContinuousAt (V i) 0:=by
    have ht:ContinuousAt (fun t:ℂ=>t^(q i)) 0:=continuousAt_id.pow _
    have hh:ContinuousAt (fun t:ℂ=>v i (t^(q i))) 0:=
      (hvd i).continuousAt.comp_of_eq ht (by simp [Nat.ne_of_gt (hq i)])
    exact continuousAt_const.mul hh
  have hVnz(i:I):V i 0≠0:=by
    rw [hV0]
    have hC:((ρ i.1:ℝ):ℂ)≠0:=by exact_mod_cast (hρ i.1).ne'
    exact mul_ne_zero hC (hw i)
  have hVinj(i a:I)(hqeq:q i=q a)(hveq:V i 0=V a 0):i=a:=by
    have hk:i.1=a.1:=commonScale_injective hL hdvd hqeq
    have hρeq:ρ i.1=ρ a.1:=congrArg ρ hk
    rw [hV0,hV0,hρeq] at hveq
    have hC:((ρ a.1:ℝ):ℂ)≠0:=by exact_mod_cast (hρ a.1).ne'
    have hwEq:(i.2:ℂ)=(a.2:ℂ):=mul_left_cancel₀ hC hveq
    cases i with
    | mk ki wi =>
      cases a with
      | mk ka wa =>
        dsimp at hk
        subst ka
        have h:wi=wa:=Subtype.ext hwEq
        subst wa
        rfl
  have hZdistinct:=finite_scaled_branches_distinct V q hVc hVnz hVinj
  have hZroot(i:I):∀ᶠ t in 𝓝 (0:ℂ),(laguerreT m n (σ*t^L-j-n)).IsRoot (Z i t):=by
    have ht:Tendsto (fun t:ℂ=>t^(q i)) (𝓝 0) (𝓝 0):=by
      have hc':ContinuousAt (fun t:ℂ=>t^(q i)) 0:=continuousAt_id.pow _
      simpa [Nat.ne_of_gt (hq i)] using hc'.tendsto
    have hres:=ht.eventually (he i)
    filter_upwards [hres] with t ht
    have heq:((ρ i.1:ℝ):ℂ)*t^(q i)*v i (t^(q i))=Z i t:=by unfold Z V;ring
    change (laguerreT m n (σ*(t^(q i))^(H i.1)-j-n)).eval
      (((ρ i.1:ℝ):ℂ)*t^(q i)*v i (t^(q i)))=0 at ht
    rw [← pow_mul,hqmul,heq] at ht
    exact ht
  have hZc(i:I):ContinuousAt (Z i) 0:=(continuousAt_id.pow _).mul (hVc i)
  have hZ0(i:I):Z i 0=0:=by unfold Z;rw [zero_pow (Nat.ne_of_gt (hq i)),zero_mul]
  have hZlim(i:I):Tendsto (Z i) (𝓝 (0:ℂ)) (𝓝 (0:ℂ)):=by simpa [hZ0] using (hZc i).tendsto
  -- Actual nonzero remainder, using the already proved differentiable
  -- simple-root continuation at L=1 and composing with sigma*t^L.
  have hp:p≠0:=by
    intro hz
    have hd:=laguerreT_degree m n (-(j:ℂ)-n)
    change p.natDegree=_ at hd
    rw [hz,Polynomial.natDegree_zero] at hd
    exact (Nat.ne_of_gt (Nat.mul_pos hn (by omega))) hd.symm
  have hR(a:R):p.IsRoot a∧(a:ℂ)≠0:=(nonzeroRootFinset_mem hp a).mp a.property
  have hB(a:R):=laguerre_nonzero_branch (L:=1) hn (by norm_num) a (hR a).2 (hR a).1
  choose ua hua huad hue using hB
  let U:R→ℂ→ℂ:=fun a t=>ua a (σ*t^L)
  have hP0:σ*(0:ℂ)^L=0:=by simp [Nat.ne_of_gt hL]
  have hPc:ContinuousAt (fun t:ℂ=>σ*t^L) 0:=continuousAt_const.mul (continuousAt_id.pow _)
  have hP:Tendsto (fun t:ℂ=>σ*t^L) (𝓝 0) (𝓝 0):=by simpa [hP0] using hPc.tendsto
  have hU0(a:R):U a 0=a:=by unfold U; rw [hP0,hua a]
  have hUc(a:R):ContinuousAt (U a) 0:=(huad a).continuousAt.comp_of_eq hPc hP0
  have hUlim(a:R):Tendsto (U a) (𝓝 (0:ℂ)) (𝓝 (a:ℂ)):=by simpa [hU0] using (hUc a).tendsto
  have hUroot(a:R):∀ᶠ t in 𝓝 (0:ℂ),(laguerreT m n (σ*t^L-j-n)).IsRoot (U a t):=by
    have h:=hP.eventually (hue a)
    simpa only [pow_one,U,Polynomial.IsRoot] using h
  have hUinj:Function.Injective (fun a:R=>U a 0):=by intro a b h;apply Subtype.ext;simpa [hU0] using h
  have hUdistinct:=finite_branches_distinct U hUc hUinj
  have hcross:∀ᶠ t in 𝓝 (0:ℂ),∀ i:I,∀ a:R,Z i t≠U a t:=by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro a
    have hne:Z i 0-U a 0≠0:=by rw [hZ0,hU0,zero_sub];exact neg_ne_zero.mpr (hR a).2
    exact ((hZc i).sub (hUc a)).eventually_ne hne |>.mono (fun t ht=>sub_ne_zero.mp ht)
  have htot:Fintype.card I=J*N:=by
    unfold I
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe,hcard]
    rw [Fin.sum_univ_eq_sum_range (fun k:ℕ=>edgeWidth J N (k+1))]
    exact edgeWidth_sum_min J N
  have htot':Fintype.card (I⊕R)=n*(m+1):=by
    rw [Fintype.card_sum]
    have hc:=nonzeroRootFinset_card hp (fun z hz hr=>laguerre_nonzero_roots_simple m n hn _ z hz hr)
    change R.card+p.rootMultiplicity 0=p.natDegree at hc
    rw [show p.rootMultiplicity 0=J*N from hm,show p.natDegree=n*(m+1) from laguerreT_degree _ _ _] at hc
    rw [htot,Fintype.card_coe]
    omega
  have hall:∀ᶠ t in 𝓝[≠] (0:ℂ),
      let F:=laguerreT m n (σ*t^L-j-n)
      let w:I⊕R→ℂ:=Sum.elim (fun i=>Z i t) (fun a=>U a t)
      (∀ i,F.IsRoot (w i))∧Function.Injective w∧F.roots.Nodup∧(∀ x:ℂ,F.IsRoot x→∃ i,x=w i):=by
    filter_upwards [(Filter.eventually_all.mpr hZroot).filter_mono nhdsWithin_le_nhds,
      hZdistinct,(Filter.eventually_all.mpr hUroot).filter_mono nhdsWithin_le_nhds,
      hUdistinct.filter_mono nhdsWithin_le_nhds,hcross.filter_mono nhdsWithin_le_nhds]
      with t hzr hzd hur hud hct
    let F:=laguerreT m n (σ*t^L-j-n)
    let w:I⊕R→ℂ:=Sum.elim (fun i=>Z i t) (fun a=>U a t)
    change (∀ i,F.IsRoot (w i))∧Function.Injective w∧F.roots.Nodup∧_
    have hd:F.natDegree=n*(m+1):=laguerreT_degree _ _ _
    have hf:F≠0:=by
      intro h;rw [h,Polynomial.natDegree_zero] at hd
      exact (Nat.ne_of_gt (Nat.mul_pos hn (by omega))) hd.symm
    have hroots(i:I⊕R):F.IsRoot (w i):=by
      cases i with
      | inl i=>exact hzr i
      | inr a=>exact hur a
    have hwi:Function.Injective w:=by
      intro i a hh
      cases i with
      | inl i=>
        cases a with
        | inl a=>exact congrArg Sum.inl (hzd hh)
        | inr a=>exact False.elim (hct i a hh)
      | inr i=>
        cases a with
        | inl a=>exact False.elim (hct a i hh.symm)
        | inr a=>exact congrArg Sum.inr (hud hh)
    exact ⟨hroots,hwi,root_family_no_multiplicity F w hf hroots hwi (htot'.trans hd.symm),
      root_family_exhausts F w hf hroots hwi (htot'.trans hd.symm)⟩
  -- The same roots, with the positive-real direction and the individual
  -- real powers in the published expansions.
  let z:I→ℝ→ℂ:=fun i ε=>Z i (realRamify L ε)
  let u:R→ℝ→ℂ:=fun a ε=>U a (realRamify L ε)
  have hzlim(i:I):Tendsto (z i) (𝓝[>] (0:ℝ)) (𝓝 (0:ℂ)):=(hZlim i).comp (realRamify_tendsto hL)
  have hulim(a:R):Tendsto (u a) (𝓝[>] (0:ℝ)) (𝓝 (a:ℂ)):=(hUlim a).comp (realRamify_tendsto hL)
  have hzerr(i:I):
      (fun ε:ℝ=>z i ε-((ρ i.1:ℝ):ℂ)*((ε^(1/(H i.1:ℝ)):ℝ):ℂ)*i.2)=O[𝓝[>] (0:ℝ)]
        (fun ε:ℝ=>((ε^(2/(H i.1:ℝ)):ℝ):ℂ)):=by
    have he:=differentiable_ray_error (v i) (i.2:ℂ) (ρ i.1) (hv i) (hvd i)
    have h:=he.comp_tendsto (realRamify_tendsto (hH i.1))
    refine h.congr' ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hpos:0<ε:=hε
      have hh:(realRamify L ε)^(q i)=realRamify (H i.1) ε:=
        realRamify_div_pow hL (hH i.1) (hdvd i.1) hpos.le
      dsimp only [Function.comp_apply,z,Z,V]
      rw [hh]
      unfold realRamify
      ring
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact realRamify_sq (show 0<ε from hε).le
  obtain ⟨C,hC,herr⟩:=finite_real_ray_uniform (fun i:I=>H i.1)
    (fun i ε=>z i ε-((ρ i.1:ℝ):ℂ)*((ε^(1/(H i.1:ℝ)):ℝ):ℂ)*i.2) hzerr
  obtain ⟨r,hr,hrR⟩:=finite_positive_radius (fun a:R=>‖(a:ℂ)‖)
    (fun a=>norm_pos_iff.mpr (hR a).2)
  have hzr:∀ᶠ (ε:ℝ) in 𝓝[>] (0:ℝ),∀ i:I,‖z i ε‖<r:=by
    apply Filter.eventually_all.mpr
    intro i
    exact ((hzlim i).eventually (Metric.ball_mem_nhds (0:ℂ) hr)).mono
      (fun ε h=>by simpa [Metric.mem_ball,dist_zero_right] using h)
  have hur:∀ᶠ (ε:ℝ) in 𝓝[>] (0:ℝ),∀ a:R,r<‖u a ε‖:=by
    apply Filter.eventually_all.mpr
    intro a
    have hnorm:Tendsto (fun ε:ℝ=>‖u a ε‖) (𝓝[>] (0:ℝ)) (𝓝 ‖(a:ℂ)‖):=
      (continuous_norm.tendsto _).comp (hulim a)
    exact hnorm.eventually (Ioi_mem_nhds (hrR a))
  refine ⟨S,ρ,C,r,z,u,hC,hr,fun k=>⟨hcard k,hS k,hρ k,hcoef k,hρexact k⟩,htot,htot',hzlim,hulim,?_⟩
  have hreal:= (realRamify_tendsto_punctured hL).eventually hall
  filter_upwards [hreal,herr,hzr,hur,self_mem_nhdsWithin] with ε ha he hz hu hε
  have hpos:0<ε:=hε
  have hpow:=realRamify_pow hL hpos.le
  dsimp only at ha
  rw [hpow] at ha
  let w:I⊕R→ℂ:=Sum.elim (fun i=>z i ε) (fun a=>u a ε)
  change (∀ i:I⊕R,(laguerreT m n (σ*(ε:ℂ)-j-n)).IsRoot (w i)) ∧
    Function.Injective w ∧ (laguerreT m n (σ*(ε:ℂ)-j-n)).roots.Nodup ∧
    (∀ x:ℂ,(laguerreT m n (σ*(ε:ℂ)-j-n)).IsRoot x→∃ i,x=w i) at ha
  refine ⟨fun i=>⟨hz i,he i⟩,hu,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2,?_⟩
  intro x hxr hx
  obtain ⟨i,hi⟩:=ha.2.2.2 x hx
  cases i with
  | inl i=>exact ⟨i,hi⟩
  | inr a=>
    change x=u a ε at hi
    rw [hi] at hxr
    exact False.elim (not_lt_of_ge (hu a).le hxr)

theorem firstRegime_joint_directional_root_rays {m n j:ℕ}
    (hn:0<n)(hj:j≤m+1)(σ:ℂ)(hσ:σ≠0):
    actualDirectionalJoin m n j j n (fun k=>n+k.val+1) σ:=by
  apply actual_directional_join hn _ σ hσ (laguerreT_origin_multiplicity hj)
  intro k
  simpa [Nat.add_assoc] using
    (firstRegime_normalized_rays_differentiable hj (r:=k.val+1) (by omega)
      (by have :=k.isLt;omega) (by have :=k.isLt;omega))

theorem secondRegime_joint_directional_root_rays {m n j:ℕ}
    (hn:0<n)(hj1:m+1<j)(hj2:j≤m+n+1)(σ:ℂ)(hσ:σ≠0):
    actualDirectionalJoin m n j (m+n+1-j) (m+1)
      (fun k=>n+(j-m+(k.val+1)-1)) σ:=by
  apply actual_directional_join hn _ σ hσ (secondRegime_origin_multiplicity hn hj1 hj2)
  intro k
  exact secondRegime_normalized_rays_differentiable hn hj1 hj2 (r:=k.val+1)
    (by omega) (by have :=k.isLt;omega) (by have :=k.isLt;omega)

end
end LaguerreDiscriminant
