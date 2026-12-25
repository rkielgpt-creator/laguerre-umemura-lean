module
public import LaguerreGroupedProducts
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1000000

def coalescentRatios (m n:ℕ) (k:Fin (min (m+1) n)):ℂ :=
  -(edgeNextCoeff m n (m+1) (m+1) n k)/(edgePrevCoeff m n (m+1) (m+1) n k)

/-- An exact finite prefactor formula from the all-coalescent parameter;
no generalized Hermite discriminant evaluation is assumed. The factors
are the binomial ratios on the previously verified Newton edges. -/
theorem laguerre_exact_prefactor (m n:ℕ) (hn:0<n) :
    (laguerreResultantBi m n).leadingCoeff =
      (laguerreT m n 0).leadingCoeff^(n*(m+1)+(n*(m+1)-1)) *
        fullGroupProduct (fun k:Fin (min (m+1) n)=>edgeWidth (m+1) n (k.val+1)) (coalescentRatios m n) /
        otherExceptionalProduct m n (-(m+1:ℂ)) := by
  classical
  obtain ⟨S,L,v,hc,hL,hcard,hdvd,hdata,hform⟩ := coalescent_prefactor m n hn
  let h : Fin (min (m+1) n)→ℕ := fun k=>edgeWidth (m+1) n (k.val+1)
  let q : Fin (min (m+1) n)→ℕ := fun k=>L/h k
  let a := coalescentRatios m n
  have hh (k:Fin (min (m+1) n)) : 0<h k := edgeWidth_pos
    (by have := k.isLt; omega) (by have := k.isLt; omega)
  have hq : StrictMono q := by
    intro i j hij
    have hwidth : h j≤h i := by
      change m+1+n+1-2*(j.val+1) ≤ m+1+n+1-2*(i.val+1)
      have hi : i.val<j.val := hij
      omega
    have hle : q i≤q j := quotient_order_monotone (hh i) (hh j) (hdvd i) (hdvd j) hwidth hL
    exact lt_of_le_of_ne hle (fun he=>ne_of_lt hij (commonScale_injective hL hdvd he))
  have hr (i:Fin (min (m+1) n)) (z:ℂ) (hz:z∈S i) : z^(h i)=a i := by
    let u : Σ k,(S k:Type) := ⟨i,⟨z,hz⟩⟩
    have he := (hdata u).2.2
    change edgePrevCoeff m n (m+1) (m+1) n i*z^(h i)+edgeNextCoeff m n (m+1) (m+1) n i=0 at he
    have ha : edgePrevCoeff m n (m+1) (m+1) n i≠0 :=
      deformedWronskian_vertex_nonzero (by omega) (by have := i.isLt; omega) (by have := i.isLt; omega)
    unfold a coalescentRatios
    apply (eq_div_iff ha).mpr
    linear_combination he
  have hgroup := grouped_scaled_product S h q a hh hcard hq hr v hc (fun i=>(hdata i).1)
  change (∏ i : (Σ k,(S k:Type)),∏ j∈univ.erase i,
      evalC0 0 (scaledDifferenceC0 (q i.1) (q j.1) (v i) (v j) (hc i) (hc j))) =
      fullGroupProduct h a at hgroup
  rw [hform]
  change _ * (∏ i : (Σ k,(S k:Type)),∏ j∈univ.erase i,
      evalC0 0 (scaledDifferenceC0 (q i.1) (q j.1) (v i) (v j) (hc i) (hc j))) / _ =
      _ * fullGroupProduct h a / _
  rw [hgroup]

end
end LaguerreDiscriminant
