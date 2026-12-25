module
public import LaguerreCoalescentPrefactor
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem binomial_factorization (S:Finset ℂ) (h:ℕ) (a:ℂ) (hh:0<h)
    (hcard:S.card=h) (hr:∀ z∈S,z^h=a) :
    (X:ℂ[X])^h-Polynomial.C a=∏ z:S,(X-Polynomial.C (z:ℂ)) := by
  classical
  let f : ℂ[X] := X^h-Polynomial.C a
  let p : ℂ[X] := ∏ z:S,(X-Polynomial.C (z:ℂ))
  have hf : f.Monic := Polynomial.monic_X_pow_sub_C a (Nat.ne_of_gt hh)
  have hp : p.Monic := Polynomial.monic_prod_X_sub_C _ _
  have hd : f.natDegree=h := Polynomial.natDegree_X_pow_sub_C a
  have hpd : p.natDegree=h := by
    rw [show p.natDegree=Fintype.card S from cluster_polynomial_degree (fun z:S=>(z:ℂ)),Fintype.card_coe,hcard]
  obtain ⟨g,hg⟩ := products_root_factor (fun z:S=>(z:ℂ)) f Subtype.val_injective
    (by intro z; unfold f; simp [hr z z.property])
  change f=p*g at hg
  have hgn : g≠0 := by intro h0; rw [h0,mul_zero] at hg; exact hf.ne_zero hg
  have hgd := congrArg Polynomial.natDegree hg
  rw [Polynomial.natDegree_mul hp.ne_zero hgn,hd,hpd] at hgd
  have hg0 : g.natDegree=0 := by omega
  have hlead := congrArg Polynomial.leadingCoeff hg
  rw [hf.leadingCoeff,Polynomial.leadingCoeff_mul,hp.leadingCoeff,one_mul] at hlead
  have hge : g=1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hg0,←show g.leadingCoeff=g.coeff 0 by unfold Polynomial.leadingCoeff;rw [hg0],←hlead,Polynomial.C_1]
  change f=p
  rw [hg,hge,mul_one]

theorem binomial_root_product (S:Finset ℂ) (h:ℕ) (a:ℂ) (hh:0<h)
    (hcard:S.card=h) (hr:∀ z∈S,z^h=a) :
    (∏ z:S,(z:ℂ))=(-1:ℂ)^(h+1)*a := by
  classical
  have h0 := congrArg (fun p:ℂ[X] => p.eval 0) (binomial_factorization S h a hh hcard hr)
  simp only [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
    zero_pow (Nat.ne_of_gt hh),zero_sub,Polynomial.eval_prod] at h0
  have hneg : (∏ z:S,-(z:ℂ))=(-1:ℂ)^h*(∏ z:S,(z:ℂ)) := by
    calc
      _ = ∏ z:S,(-1:ℂ)*(z:ℂ) := by apply Finset.prod_congr rfl; intro z hz; ring
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,hcard]
  rw [hneg] at h0
  calc
    _ = (-1:ℂ)^h*((-1:ℂ)^h*(∏ z:S,(z:ℂ))) := by
      rw [←mul_assoc,←mul_pow]; norm_num
    _ = _ := by rw [←h0,pow_succ]; ring

theorem binomial_root_ordered_product (S:Finset ℂ) (h:ℕ) (a:ℂ) (hh:0<h)
    (hcard:S.card=h) (hr:∀ z∈S,z^h=a) :
      (∏ i:S,∏ j∈univ.erase i,((i:ℂ)-(j:ℂ))) =
        (h:ℂ)^h*((-1:ℂ)^(h+1)*a)^(h-1) := by
  classical
  have hfact := binomial_factorization S h a hh hcard hr
  have hval (i:S) : (∏ j∈univ.erase i,((i:ℂ)-(j:ℂ)))=(h:ℂ)*(i:ℂ)^(h-1) := by
    have hd := derivative_eval_cluster (fun z:S=>(z:ℂ)) (1:ℂ[X]) i
    rw [mul_one,←hfact,Polynomial.derivative_sub,Polynomial.derivative_X_pow,Polynomial.derivative_C,sub_zero] at hd
    simpa [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C] using hd.symm
  simp_rw [hval,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_coe,hcard]
  rw [Finset.prod_pow,binomial_root_product S h a hh hcard hr]

end
end LaguerreDiscriminant
