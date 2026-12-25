module
public import LaguerreFullCluster
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

def otherExceptionalProduct (m n:ℕ) (α:ℂ) : ℂ :=
    ∏ i∈(range (m+n)).erase m, (α+((i+1:ℕ):ℂ))^(exceptionalOrder m n (i+1))

theorem otherExceptionalProduct_ne_zero (m n : ℕ) :
    otherExceptionalProduct m n (-(m+1:ℂ))≠0 := by
  unfold otherExceptionalProduct
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  apply pow_ne_zero
  intro hz
  have h : ((i+1:ℕ):ℂ)=((m+1:ℕ):ℂ) := by push_cast at hz ⊢; linear_combination hz
  exact (Finset.mem_erase.mp hi).1 (Nat.add_right_cancel (Nat.cast_injective h))

theorem laguerreResultant_coalescent_eval (m n L:ℕ) (hn:0<n) (t:ℂ) :
    (laguerreResultantBi m n).eval (t^L-(m+1:ℂ))=
      t^(L*localOrderNat (m+1) n)*
        ((laguerreResultantBi m n).leadingCoeff*otherExceptionalProduct m n (t^L-(m+1:ℂ))) := by
  conv_lhs => rw [laguerre_discriminant_factorization m n hn,Polynomial.eval_mul,Polynomial.eval_C]
  let f := fun i:ℕ => (X-Polynomial.C (-((i+1:ℕ):ℂ)))^(exceptionalOrder m n (i+1))
  have hmem : m∈range (m+n) := Finset.mem_range.mpr (by omega)
  have hP : exceptionalProduct m n = f m * ∏ i∈(range (m+n)).erase m,f i := by
    unfold exceptionalProduct f
    rw [mul_comm,Finset.prod_erase_mul _ _ hmem]
  rw [hP,Polynomial.eval_mul,Polynomial.eval_prod]
  unfold f otherExceptionalProduct
  simp only [Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_neg_eq_add]
  have h : exceptionalOrder m n (m+1)=localOrderNat (m+1) n := by simp [exceptionalOrder]
  rw [h,show t^L-(m+1:ℂ)+((m+1:ℕ):ℂ)=t^L by push_cast;ring,←pow_mul]
  ring

theorem coalescent_prefactor (m n:ℕ) (hn:0<n) :
    ∃ (S : Fin (min (m+1) n)→Finset ℂ) (L : ℕ)
      (v : (Σ k, (S k : Type))→ℂ→ℂ)
      (hc : ∀ i, ContinuousAt (v i) 0),
      0<L ∧ (∀ k, (S k).card=edgeWidth (m+1) n (k.val+1)) ∧
      (∀ k : Fin (min (m+1) n), edgeWidth (m+1) n (k.val+1)∣L) ∧
      (∀ i : (Σ k, (S k : Type)), v i 0=i.2 ∧ (i.2:ℂ)≠0 ∧
        edgePrevCoeff m n (m+1) (m+1) n i.1*(i.2:ℂ)^(edgeWidth (m+1) n (i.1.val+1))+
          edgeNextCoeff m n (m+1) (m+1) n i.1=0) ∧
      (laguerreResultantBi m n).leadingCoeff =
        (laguerreT m n 0).leadingCoeff^(n*(m+1)+(n*(m+1)-1)) *
          (∏ i : (Σ k, (S k : Type)),∏ j∈univ.erase i,
            evalC0 0 (scaledDifferenceC0
              (L/edgeWidth (m+1) n (i.1.val+1)) (L/edgeWidth (m+1) n (j.1.val+1))
              (v i) (v j) (hc i) (hc j))) / otherExceptionalProduct m n (-(m+1:ℂ)) := by
  classical
  obtain ⟨S,L,v,hL,hcard,hdvd,htot,hdata,hevent⟩ := actual_firstRegime_groups (m:=m) (n:=n) (j:=m+1) (by omega)
  let I := Σ k, (S k : Type)
  let q : I→ℕ := fun i=>L/edgeWidth (m+1) n (i.1.val+1)
  let F : ℂ→ℂ[X] := fun t=>laguerreT m n (t^L-(m+1:ℕ)-n)
  let c := (laguerreT m n 0).leadingCoeff
  let d := n*(m+1)
  have hc (i : I) : ContinuousAt (v i) 0 := (hdata i).2.1
  have hdt : Fintype.card I=d := by unfold d I; rw [htot,mul_comm]
  have he : ∀ᶠ t in 𝓝[≠] (0:ℂ), (F t).natDegree=d ∧ (F t).leadingCoeff=c ∧ F t≠0 ∧
      (∀ i,(F t).eval (t^(q i)*v i t)=0) ∧ Function.Injective (fun i=>t^(q i)*v i t) := by
    filter_upwards [hevent] with t ht
    have hdeg : (F t).natDegree=d := laguerreT_degree m n _
    have hlead : (F t).leadingCoeff=c := by unfold F c; rw [laguerreT_leadingCoeff,laguerreT_leadingCoeff]
    have hf : F t≠0 := by intro hz; rw [hz,Polynomial.natDegree_zero] at hdeg; exact (Nat.ne_of_gt (Nat.mul_pos hn (by omega))) hdeg.symm
    exact ⟨hdeg,hlead,hf,ht.1,ht.2⟩
  obtain ⟨G,hGc,hG,hG0⟩ := scaled_full_resultant F c d q v hc he hdt
  let H : ℂ→ℂ := fun t=>(laguerreResultantBi m n).leadingCoeff*otherExceptionalProduct m n (t^L-(m+1:ℂ))
  have hHc : ContinuousAt H 0 := by
    unfold H otherExceptionalProduct
    fun_prop
  have hH : ∀ t:ℂ, derivativeResultant (F t) = t^(L*localOrderNat (m+1) n)*H t := by
    intro t
    unfold F H
    rw [←laguerreResultantBi_eval m n (t^L-(m+1:ℕ))]
    simpa only [Nat.cast_add,Nat.cast_one] using laguerreResultant_coalescent_eval m n L hn t
  have hqpos (k : Fin (min (m+1) n)) : 0<edgeWidth (m+1) n (k.val+1) := edgeWidth_pos
    (by have := k.isLt;omega) (by have := k.isLt;omega)
  have hqanti : Antitone (fun k : Fin (min (m+1) n)=>edgeWidth (m+1) n (k.val+1)) := by
    intro k l hkl
    change m+1+n+1-2*(l.val+1) ≤ m+1+n+1-2*(k.val+1)
    have hh : k.val≤l.val := hkl
    omega
  have hsum := sigma_clusterOrder (fun k : Fin (min (m+1) n)=>edgeWidth (m+1) n (k.val+1)) S hcard hqpos hqanti hdvd hL
  change clusterOrder q=L*localOrderNat (m+1) n at hsum
  have heq : H =ᶠ[𝓝[≠] (0:ℂ)] G := by
    filter_upwards [hG,self_mem_nhdsWithin] with t ht htn
    rw [hH,hsum] at ht
    exact mul_left_cancel₀ (pow_ne_zero _ htn) ht
  have hHt : Tendsto H (𝓝[≠] (0:ℂ)) (𝓝 (H 0)) := hHc.tendsto.mono_left nhdsWithin_le_nhds
  have hGt : Tendsto G (𝓝[≠] (0:ℂ)) (𝓝 (G 0)) := hGc.tendsto.mono_left nhdsWithin_le_nhds
  have h0 : H 0=G 0 := tendsto_nhds_unique hHt (hGt.congr' heq.symm)
  refine ⟨S,L,v,hc,hL,hcard,hdvd,?_,?_⟩
  · intro i
    exact ⟨(hdata i).1,(hdata i).2.2.1,(hdata i).2.2.2⟩
  · have hOther := otherExceptionalProduct_ne_zero m n
    apply (eq_div_iff hOther).mpr
    unfold H at h0
    rw [zero_pow (Nat.ne_of_gt hL),zero_sub,hG0] at h0
    exact h0

end
end LaguerreDiscriminant
