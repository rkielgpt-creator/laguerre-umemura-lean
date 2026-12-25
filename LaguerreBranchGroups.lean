module
public import LaguerreRootRays
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Filter
open scoped Topology
noncomputable section

theorem binomial_rootset (a b : ℂ) (h : ℕ) (ha : a≠0) (hb : b≠0) (hh : 0<h) :
    ∃ S : Finset ℂ, S.card=h ∧ ∀ w∈S, w≠0 ∧ a*w^h+b=0 := by
  classical
  let p : ℂ[X] := X^h-Polynomial.C (-b/a)
  have hc : (h:ℂ)≠0 := by exact_mod_cast Nat.ne_of_gt hh
  have hd : -b/a≠0 := div_ne_zero (neg_ne_zero.mpr hb) ha
  have hsep : p.Separable := separable_X_pow_sub_C (-b/a) hc hd
  have hp : p≠0 := X_pow_sub_C_ne_zero hh _
  let S := p.roots.toFinset
  refine ⟨S,?_,?_⟩
  · dsimp [S]
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ←(IsAlgClosed.splits p).natDegree_eq_card_roots]
    exact natDegree_X_pow_sub_C _
  · intro w hw
    have hroot : p.IsRoot w := (Polynomial.mem_roots hp).mp (Multiset.mem_toFinset.mp hw)
    unfold Polynomial.IsRoot p at hroot
    simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C] at hroot
    have hw0 : w^h= -b/a := sub_eq_zero.mp hroot
    refine ⟨?_,?_⟩
    · intro hzero
      rw [hzero,zero_pow (Nat.ne_of_gt hh)] at hw0
      exact hd hw0.symm
    · rw [hw0]
      field_simp
      ring

theorem finite_branches_distinct {ι : Type*} [Finite ι] (u : ι→ℂ→ℂ)
    (hcont : ∀ i, ContinuousAt (u i) 0) (hinj : Function.Injective (fun i => u i 0)) :
    ∀ᶠ t in 𝓝 (0:ℂ), Function.Injective (fun i => u i t) := by
  rw [show (fun t : ℂ => Function.Injective (fun i => u i t)) =
      (fun t => ∀ i j : ι, i≠j → u i t≠u j t) by
    funext t; apply propext; constructor
    · intro h i j hne he; exact hne (h he)
    · intro h i j he; by_contra hn; exact h i j hn he]
  apply Filter.eventually_all.mpr
  intro i
  apply Filter.eventually_all.mpr
  intro j
  by_cases h : i=j
  · exact Filter.Eventually.of_forall (by simp [h])
  · have hd : ContinuousAt (fun t => u i t-u j t) 0 := (hcont i).sub (hcont j)
    exact (hd.eventually_ne (sub_ne_zero.mpr (fun he => h (hinj he)))).mono (by intro t ht _; exact sub_ne_zero.mp ht)

/-- Distinct valuation scales cannot collide near the origin, whenever
the leading coefficient of the lower valuation is nonzero. -/
theorem scaled_branches_eventually_distinct (u v : ℂ→ℂ) (p q : ℕ)
    (hpq : p<q) (hu : ContinuousAt u 0) (hv : ContinuousAt v 0) (hne : u 0≠0) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), t^p*u t≠t^q*v t := by
  have hcon : ContinuousAt (fun t : ℂ => t^(q-p)*v t) 0 :=
    (continuousAt_id.pow _).mul hv
  have h0 : (0:ℂ)^(q-p)*v 0=0 := by simp [show q-p≠0 by omega]
  have hd : ContinuousAt (fun t => u t-t^(q-p)*v t) 0 := hu.sub hcon
  have hlocal : ∀ᶠ t in 𝓝 (0:ℂ), u t≠t^(q-p)*v t :=
    (hd.eventually_ne (by change u 0-0^(q-p)*v 0≠0; rw [h0,sub_zero]; exact hne)).mono (fun t ht => sub_ne_zero.mp ht)
  have hlocal' : ∀ᶠ t in 𝓝[≠] (0:ℂ), u t≠t^(q-p)*v t := hlocal.filter_mono nhdsWithin_le_nhds
  filter_upwards [hlocal',self_mem_nhdsWithin] with t ht ht0
  intro he
  have hs : t≠0 := by simpa using ht0
  rw [show q=p+(q-p) by omega,pow_add,mul_assoc] at he
  exact ht (mul_left_cancel₀ (pow_ne_zero _ hs) he)

/-- On any Newton edge whose two initial coefficients are nonzero, there
are h distinct normalized limiting directions and simultaneous actual root
branches, with no pairwise collisions at nonzero sufficiently small t. -/
theorem binomial_branch_group (P : BiPoly) (h : ℕ) (a b : ℂ)
    (ha : a≠0) (hb : b≠0) (hh : 0<h)
    (hbranch : ∀ w : ℂ, w≠0 → a*w^h+b=0 → ∃ u : ℂ→ℂ, u 0=w ∧ ContinuousAt u 0 ∧
      (∀ᶠ t in 𝓝 (0:ℂ), (P.map (Polynomial.evalRingHom (t^h))).eval (t*u t)=0)) :
    ∃ (S : Finset ℂ) (u : S→ℂ→ℂ),
      S.card=h ∧ (∀ i : S, (i:ℂ)≠0 ∧ a*(i:ℂ)^h+b=0 ∧ u i 0=i ∧ ContinuousAt (u i) 0) ∧
      (∀ᶠ t in 𝓝[≠] (0:ℂ),
        (∀ i : S, (P.map (Polynomial.evalRingHom (t^h))).eval (t*u i t)=0) ∧
        Function.Injective (fun i : S => t*u i t)) := by
  classical
  obtain ⟨S,hS,hroots⟩ := binomial_rootset a b h ha hb hh
  have hB (i : S) := hbranch i (hroots i i.property).1 (hroots i i.property).2
  choose u hu hc he using hB
  refine ⟨S,u,hS,?_,?_⟩
  · intro i
    exact ⟨(hroots i i.property).1,(hroots i i.property).2,hu i,hc i⟩
  · have hroot := Filter.eventually_all.mpr he
    have hinj : Function.Injective (fun i : S => u i 0) := by
      intro i j hj
      apply Subtype.ext
      simpa only [hu i,hu j] using hj
    have hd := finite_branches_distinct u hc hinj
    filter_upwards [hroot.filter_mono nhdsWithin_le_nhds,hd.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t hrt hdt ht
    refine ⟨hrt,?_⟩
    intro i j he'
    exact hdt (mul_left_cancel₀ (by simpa using ht) he')

end
end LaguerreDiscriminant
