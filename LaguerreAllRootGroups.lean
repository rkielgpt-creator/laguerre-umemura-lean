module
public import LaguerreCommonBranches
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Filter Finset
open scoped Topology
noncomputable section

/-- All origin-cluster branches coexist under a single ramified parameter.
Each edge contributes its full binomial root set and the family is eventually
injective; the sum of its cardinalities is the exact origin multiplicity j*n. -/
theorem all_origin_branches (P : BiPoly) (j n : ℕ)
    (a b : Fin (min j n)→ℂ) (ha : ∀ k,a k≠0) (hb : ∀ k,b k≠0)
    (hbranch : ∀ (k : Fin (min j n)) (w : ℂ), w≠0 →
      a k*w^(edgeWidth j n (k.val+1))+b k=0 →
      ∃ u : ℂ→ℂ, u 0=w ∧ ContinuousAt u 0 ∧
        (∀ᶠ t in 𝓝 (0:ℂ), (P.map (Polynomial.evalRingHom (t^(edgeWidth j n (k.val+1))))).eval (t*u t)=0)) :
    ∃ (S : Fin (min j n)→Finset ℂ) (L : ℕ) (v : (Σ k, (S k : Type))→ℂ→ℂ),
      0<L ∧ (∀ k, (S k).card=edgeWidth j n (k.val+1)) ∧
      (∀ k : Fin (min j n), edgeWidth j n (k.val+1)∣L) ∧
      Fintype.card (Σ k, (S k : Type))=j*n ∧
      (∀ i : (Σ k, (S k : Type)), v i 0=i.2 ∧ ContinuousAt (v i) 0 ∧
        (i.2:ℂ)≠0 ∧ a i.1*(i.2:ℂ)^(edgeWidth j n (i.1.val+1))+b i.1=0) ∧
      (∀ᶠ t in 𝓝[≠] (0:ℂ),
        (∀ i : (Σ k, (S k : Type)),
          (P.map (Polynomial.evalRingHom (t^L))).eval
            (t^(L/edgeWidth j n (i.1.val+1))*v i t)=0) ∧
        Function.Injective (fun i : (Σ k, (S k : Type)) => t^(L/edgeWidth j n (i.1.val+1))*v i t)) := by
  classical
  have hBin (k : Fin (min j n)) := binomial_rootset (a k) (b k) (edgeWidth j n (k.val+1))
    (ha k) (hb k) (edgeWidth_pos (by have := k.isLt; omega) (by have := k.isLt;omega))
  choose S hcard hroot using hBin
  obtain ⟨L,hL,hdvd⟩ := commonParameter j n
  let I := Σ k, (S k : Type)
  let q : I→ℕ := fun i => L/edgeWidth j n (i.1.val+1)
  have hB (i : I) := hbranch i.1 i.2 (hroot i.1 i.2 i.2.property).1 (hroot i.1 i.2 i.2.property).2
  choose u hu hc he using hB
  let v : I→ℂ→ℂ := fun i t => u i (t^(q i))
  have hmul (i : I) : q i*edgeWidth j n (i.1.val+1)=L := Nat.div_mul_cancel (hdvd i.1)
  have hq (i : I) : 0<q i := by
    by_contra hh
    have hz : q i=0 := by omega
    have hm := hmul i
    rw [hz,zero_mul] at hm
    omega
  have hv0 (i : I) : v i 0=(i.2:ℂ) := by
    unfold v
    rw [zero_pow (Nat.ne_of_gt (hq i)),hu i]
  have hvc (i : I) : ContinuousAt (v i) 0 := by
    have ht : ContinuousAt (fun t : ℂ=>t^(q i)) 0 := continuousAt_id.pow _
    have h := (hc i).comp_of_eq ht (by simp [Nat.ne_of_gt (hq i)])
    exact h
  have hvn (i : I) : v i 0≠0 := by rw [hv0]; exact (hroot i.1 i.2 i.2.property).1
  have hinj (i l : I) (hq' : q i=q l) (hv' : v i 0=v l 0) : i=l := by
    have hkl : i.1=l.1 := commonScale_injective hL hdvd hq'
    have hh : (i.2:ℂ)=(l.2:ℂ) := by simpa [hv0] using hv'
    cases i with | mk k i =>
      cases l with | mk l x =>
        dsimp at hkl
        subst l
        have he' : i=x := Subtype.ext hh
        subst x
        rfl
  have htot : Fintype.card I=j*n := by
    unfold I
    rw [Fintype.card_sigma]
    simp only [Fintype.card_coe,hcard]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ=>edgeWidth j n (k+1))]
    exact edgeWidth_sum_min j n
  refine ⟨S,L,v,hL,hcard,hdvd,htot,?_,?_⟩
  · intro i
    exact ⟨hv0 i,hvc i,(hroot i.1 i.2 i.2.property).1,(hroot i.1 i.2 i.2.property).2⟩
  · have hroot' (i : I) : ∀ᶠ t in 𝓝 (0:ℂ),
      (P.map (Polynomial.evalRingHom (t^L))).eval (t^(q i)*v i t)=0 := by
      have ht : Tendsto (fun t : ℂ=>t^(q i)) (𝓝 0) (𝓝 0) := by
        have hc' : ContinuousAt (fun t : ℂ=>t^(q i)) 0 := continuousAt_id.pow _
        simpa [Nat.ne_of_gt (hq i)] using hc'.tendsto
      have hres := ht.eventually (he i)
      filter_upwards [hres] with t ht
      simp only [←pow_mul,hmul] at ht
      exact ht
    have hs := Filter.eventually_all.mpr hroot'
    have hdistinct := finite_scaled_branches_distinct v q hvc hvn hinj
    filter_upwards [hs.filter_mono nhdsWithin_le_nhds,hdistinct] with t hrt hdt
    exact ⟨hrt,hdt⟩

end
end LaguerreDiscriminant
