module
public import LaguerreContinuousCoeffs
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 200000

theorem products_root_factor {ι : Type*} [Fintype ι] (z : ι→ℂ) (f : ℂ[X])
    (hinj : Function.Injective z) (hroot : ∀ i,f.eval (z i)=0) :
    (∏ i : ι, (X-Polynomial.C (z i)))∣f := by
  classical
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj hne
    exact Polynomial.pairwise_coprime_X_sub_C hinj hne
  · intro i hi
    exact Polynomial.dvd_iff_isRoot.mpr (hroot i)

theorem cluster_factorization {ι : Type*} [Fintype ι] (z : ι→ℂ) (f : ℂ[X])
    (hinj : Function.Injective z) (hroot : ∀ i,f.eval (z i)=0) :
    let p := ∏ i : ι,(X-Polynomial.C (z i))
    f=p*(f /ₘ p) := by
  dsimp
  let p := ∏ i : ι,(X-Polynomial.C (z i))
  have hm : p.Monic := Polynomial.monic_prod_X_sub_C _ _
  have hd : p∣f := products_root_factor z f hinj hroot
  have h := Polynomial.modByMonic_add_div f p
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr hd,zero_add] at h
  exact h.symm

theorem cluster_polynomial_degree {ι : Type*} [Fintype ι] (z : ι→ℂ) :
    (∏ i : ι,(X-Polynomial.C (z i))).natDegree=Fintype.card ι := by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun i hi=>Polynomial.monic_X_sub_C _)]
  simp

theorem derivative_eval_cluster {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι→ℂ) (g : ℂ[X]) (i : ι) :
    ((∏ j : ι,(X-Polynomial.C (z j)))*g).derivative.eval (z i) =
      (g.eval (z i))*(∏ j∈(Finset.univ.erase i), (z i-z j)) := by
  classical
  have hp : (∏ j:ι,(X-Polynomial.C (z j)))=
      (X-Polynomial.C (z i))*(∏ j∈(Finset.univ.erase i), (X-Polynomial.C (z j))) := by
    rw [mul_comm,Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  rw [hp,mul_assoc,Polynomial.derivative_mul,Polynomial.derivative_sub,Polynomial.derivative_X,
    Polynomial.derivative_C,sub_zero]
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_self,one_mul,zero_mul,add_zero]
  change (Polynomial.evalRingHom (z i)) (∏ j ∈ Finset.univ.erase i, (X-Polynomial.C (z j))) * g.eval (z i) = _
  rw [map_prod]
  simp [Polynomial.coe_evalRingHom,mul_comm]

/-- The resultant of the whole polynomial contains all ordered root
differences among the prescribed cluster, with a polynomial quotient
factor and evaluations of that quotient. -/
theorem partial_root_resultant_of_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι→ℂ) (f g : ℂ[X]) (hf : f≠0)
    (he : f=(∏ i : ι,(X-Polynomial.C (z i)))*g) :
    derivativeResultant f =
      g.resultant f.derivative (f.natDegree-Fintype.card ι) (f.natDegree-1) *
        (∏ i : ι,g.eval (z i)) *
        (∏ i : ι,∏ j∈Finset.univ.erase i,(z i-z j)) := by
  classical
  let p : ℂ[X] := ∏ i : ι,(X-Polynomial.C (z i))
  have hp : p.Monic := Polynomial.monic_prod_X_sub_C _ _
  have he' : f=p*g := he
  have hg : g≠0 := by
    intro hg
    rw [hg,mul_zero] at he'
    exact hf he'
  have hpg : p.natDegree=Fintype.card ι := cluster_polynomial_degree z
  have hdegree := congrArg Polynomial.natDegree he'
  rw [Polynomial.natDegree_mul hp.ne_zero hg,hpg] at hdegree
  have hgd : g.natDegree=f.natDegree-Fintype.card ι := by omega
  have hf' : f.derivative.natDegree ≤ f.natDegree-1 := Polynomial.natDegree_derivative_le _
  have hres : p.resultant f.derivative p.natDegree (f.natDegree-1)=
      ∏ i : ι,f.derivative.eval (z i) := by
    unfold p
    rw [Polynomial.resultant_prod_left _ _ _ _ (by simp [Polynomial.leadingCoeff_X_sub_C]) hf']
    apply Finset.prod_congr rfl
    intro i hi
    rw [Polynomial.natDegree_X_sub_C,Polynomial.resultant_X_sub_C_left _ _ _ hf']
  have hsplit := Polynomial.resultant_mul_left p g f.derivative (f.natDegree-1) hf'
  rw [←he'] at hsplit
  have hsum : p.natDegree+g.natDegree=f.natDegree := by rw [hpg]; exact hdegree.symm
  rw [hsum] at hsplit
  unfold derivativeResultant
  rw [hsplit,hres,hgd]
  have hval (i : ι) : f.derivative.eval (z i)=g.eval (z i)*(∏ j∈Finset.univ.erase i,(z i-z j)) := by
    rw [he]
    exact derivative_eval_cluster z g i
  simp_rw [hval]
  rw [Finset.prod_mul_distrib]
  ring

theorem partial_root_resultant {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι→ℂ) (f : ℂ[X])
    (hf : f≠0) (hinj : Function.Injective z) (hroot : ∀ i,f.eval (z i)=0) :
    let p := ∏ i : ι,(X-Polynomial.C (z i))
    let g := f /ₘ p
    derivativeResultant f =
      g.resultant f.derivative (f.natDegree-Fintype.card ι) (f.natDegree-1) *
        (∏ i : ι,g.eval (z i)) *
        (∏ i : ι,∏ j∈Finset.univ.erase i,(z i-z j)) := by
  exact partial_root_resultant_of_factor z f _ hf (cluster_factorization z f hinj hroot)

end
end LaguerreDiscriminant
