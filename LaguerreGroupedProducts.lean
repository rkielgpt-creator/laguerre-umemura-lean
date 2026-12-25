module
public import LaguerreBinomialProducts
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1000000

def groupPairProduct (h : ℕ) (a : ℂ) : ℂ := (-1:ℂ)^(h+1)*a

def groupCrossProduct (h k:ℕ) (a:ℂ) : ℂ := (groupPairProduct h a)^k

def fullGroupProduct {p:ℕ} (h:Fin p→ℕ) (a:Fin p→ℂ) : ℂ :=
    ∏ i : Fin p, ∏ j : Fin p,
      if i=j then (h i:ℂ)^(h i)*(groupPairProduct (h i) (a i))^(h i-1)
      else if i<j then groupCrossProduct (h i) (h j) (a i)
      else (-1:ℂ)^(h i*h j)*groupCrossProduct (h j) (h i) (a j)

theorem scaledDifference_at_zero (r s:ℕ) (u v:ℂ→ℂ) (hu:ContinuousAt u 0) (hv:ContinuousAt v 0) :
    evalC0 0 (scaledDifferenceC0 r s u v hu hv)=
      if r=s then u 0-v 0 else if r<s then u 0 else -v 0 := by
  unfold scaledDifferenceC0
  rcases lt_trichotomy r s with h|h|h
  · rw [dif_pos (by omega),if_neg (by omega),if_pos h]
    change u 0-0^(s-r)*v 0=u 0
    simp [zero_pow (by omega : s-r≠0)]
  · subst s
    rw [dif_pos le_rfl,if_pos rfl]
    change u 0-0^(r-r)*v 0=u 0-v 0
    simp
  · rw [dif_neg (by omega),if_neg (by omega),if_neg (by omega)]
    change 0^(r-s)*u 0-v 0= -v 0
    simp [zero_pow (by omega : r-s≠0)]

theorem prod_omit_self {ι:Type*} [Fintype ι] [DecidableEq ι] (f:ι→ℂ) (i:ι) :
    (∏ j∈univ.erase i,f j)=∏ j:ι,if j=i then 1 else f j := by
  classical
  have he : univ.erase i = univ.filter (fun j:ι=>j≠i) := by ext j; simp
  rw [he,Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro j hj
  by_cases h:j=i <;> simp [h]

theorem grouped_scaled_product {p:ℕ} (S:Fin p→Finset ℂ) (h q:Fin p→ℕ) (a:Fin p→ℂ)
    (hh:∀ i,0<h i) (hcard:∀ i,(S i).card=h i) (hq:StrictMono q)
    (hr:∀ i z, z∈S i → z^(h i)=a i)
    (v:(Σ i,(S i:Type))→ℂ→ℂ) (hc:∀ i,ContinuousAt (v i) 0) (hv:∀ i,v i 0=i.2) :
    (∏ i : (Σ k,(S k:Type)),∏ j∈univ.erase i,
      evalC0 0 (scaledDifferenceC0 (q i.1) (q j.1) (v i) (v j) (hc i) (hc j))) =
      fullGroupProduct h a := by
  classical
  let I := Σ k,(S k:Type)
  let f : I→I→ℂ := fun i j=> evalC0 0 (scaledDifferenceC0 (q i.1) (q j.1) (v i) (v j) (hc i) (hc j))
  let g : I→I→ℂ := fun i j=>if j=i then 1 else f i j
  have hg (i j:I) : g i j=
    if j=i then 1 else if i.1=j.1 then (i.2:ℂ)-(j.2:ℂ) else if i.1<j.1 then i.2 else -(j.2:ℂ) := by
    unfold g f
    rw [scaledDifference_at_zero,hv,hv]
    by_cases hij:j=i
    · simp [hij]
    · simp only [if_neg hij]
      simp only [hq.injective.eq_iff, hq.lt_iff_lt]
  change (∏ i:I,∏ j∈univ.erase i,f i j)=_
  simp_rw [prod_omit_self]
  change (∏ i:I,∏ j:I,g i j)=_
  have hsig (i:I) : (∏ j:I,g i j)=∏ l:Fin p,∏ j:S l,g i ⟨l,j⟩ :=
    Fintype.prod_sigma (fun j:I=>g i j)
  simp_rw [hsig]
  rw [Fintype.prod_sigma (fun i:I=>∏ l:Fin p,∏ j:S l,g i ⟨l,j⟩)]
  unfold fullGroupProduct
  apply Finset.prod_congr rfl
  intro k hk
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro l hl
  by_cases hkl:k=l
  · subst l
    simp only [if_pos rfl]
    have he (i:S k) : (∏ j:S k,g ⟨k,i⟩ ⟨k,j⟩)=∏ j∈univ.erase i,((i:ℂ)-(j:ℂ)) := by
      rw [prod_omit_self]
      apply Finset.prod_congr rfl
      intro j hj
      rw [hg]
      by_cases h:j=i
      · subst j; simp
      · have hn : (⟨k,j⟩:I)≠⟨k,i⟩ := fun h' => h (Sigma.mk.inj_iff.mp h').2.eq
        simp [hn,h]
    simp_rw [he]
    exact binomial_root_ordered_product (S k) (h k) (a k) (hh k) (hcard k) (hr k)
  · simp only [if_neg hkl]
    by_cases hlt:k<l
    · rw [if_pos hlt]
      have he (i:S k) (j:S l) : g ⟨k,i⟩ ⟨l,j⟩=(i:ℂ) := by
        rw [hg]
        have hn : (⟨l,j⟩:I) ≠ ⟨k,i⟩ := fun he=>hkl (congrArg Sigma.fst he).symm
        simp [hn,hkl,hlt]
      simp_rw [he,Finset.prod_const,Finset.card_univ,Fintype.card_coe,hcard]
      unfold groupCrossProduct groupPairProduct
      rw [Finset.prod_pow,binomial_root_product _ _ _ (hh k) (hcard k) (hr k)]
    · rw [if_neg hlt]
      have he (i:S k) (j:S l) : g ⟨k,i⟩ ⟨l,j⟩= -(j:ℂ) := by
        rw [hg]
        have hn : (⟨l,j⟩:I) ≠ ⟨k,i⟩ := fun he=>hkl (congrArg Sigma.fst he).symm
        simp [hn,hkl,hlt]
      simp_rw [he]
      rw [Finset.prod_const,Finset.card_univ,Fintype.card_coe,hcard]
      have hn : (∏ j:S l,-(j:ℂ))=(-1:ℂ)^(h l)*(∏ j:S l,(j:ℂ)) := by
        calc
          _ = ∏ j:S l,(-1:ℂ)*(j:ℂ) := by apply Finset.prod_congr rfl; intro j hj; ring
          _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,hcard]
      rw [hn,binomial_root_product _ _ _ (hh l) (hcard l) (hr l),mul_pow,←pow_mul]
      unfold groupCrossProduct groupPairProduct
      rw [mul_comm (h l) (h k)]

end
end LaguerreDiscriminant
