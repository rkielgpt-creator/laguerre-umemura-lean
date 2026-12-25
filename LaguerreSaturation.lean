module
public import LaguerreOrderSum
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1000000

def exceptionalProduct (m n:ℕ) : ℂ[X] :=
    ∏ i ∈ range (m+n), (X-Polynomial.C (-((i+1:ℕ):ℂ)))^(exceptionalOrder m n (i+1))

theorem exceptionalProduct_monic (m n:ℕ) : (exceptionalProduct m n).Monic := by
  unfold exceptionalProduct
  apply Polynomial.monic_prod_of_monic
  intro i hi
  exact (Polynomial.monic_X_sub_C _).pow _

theorem exceptionalProduct_degree (m n:ℕ) : (exceptionalProduct m n).natDegree =
    ∑ i ∈ range (m+n), exceptionalOrder m n (i+1) := by
  unfold exceptionalProduct
  rw [Polynomial.natDegree_prod_of_monic _ _ (by intro i hi; exact (Polynomial.monic_X_sub_C _).pow _)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one]

theorem exceptionalProduct_dvd (m n:ℕ) (hn:0<n) :
    exceptionalProduct m n ∣ laguerreResultantBi m n := by
  unfold exceptionalProduct
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj hij
    have hfun : Function.Injective (fun i:ℕ => -((i+1:ℕ):ℂ)) := by
      intro a b h
      have he : ((a+1:ℕ):ℂ)=((b+1:ℕ):ℂ) := neg_injective h
      exact Nat.add_right_cancel (Nat.cast_injective he)
    exact (Polynomial.pairwise_coprime_X_sub_C hfun hij).pow
  · intro i hi
    apply (Polynomial.le_rootMultiplicity_iff (laguerreResultantBi_ne_zero m n hn)).mp
    exact exceptionalOrder_lower hn (by have := Finset.mem_range.mp hi; omega)

theorem laguerre_discriminant_factorization (m n:ℕ) (hn:0<n) :
    laguerreResultantBi m n =
      Polynomial.C (laguerreResultantBi m n).leadingCoeff * exceptionalProduct m n := by
  let D := laguerreResultantBi m n
  let P := exceptionalProduct m n
  have hD : D≠0 := laguerreResultantBi_ne_zero m n hn
  have hm : P.Monic := exceptionalProduct_monic m n
  have hbd := laguerreResultantBi_degree_bound m n
  have hs := exceptionalOrder_sum m n hn
  have hpd := exceptionalProduct_degree m n
  obtain ⟨q,hq⟩ := exceptionalProduct_dvd m n hn
  change D=P*q at hq
  have hqn : q≠0 := by intro hz; rw [hq,hz,mul_zero] at hD; exact hD rfl
  have hdd : D.natDegree=P.natDegree+q.natDegree := by
    rw [hq,Polynomial.natDegree_mul hm.ne_zero hqn]
  change 2*D.natDegree ≤ (n*(m+1))*(n*(m+1)-1) at hbd
  change P.natDegree = ∑ i ∈ range (m+n), exceptionalOrder m n (i+1) at hpd
  have hq0 : q.natDegree=0 := by omega
  have hlead : D.leadingCoeff=q.coeff 0 := by
    rw [hq,Polynomial.leadingCoeff_mul,hm.leadingCoeff,one_mul]
    unfold Polynomial.leadingCoeff
    rw [hq0]
  change D=Polynomial.C D.leadingCoeff*P
  rw [hlead,←Polynomial.eq_C_of_natDegree_eq_zero hq0,hq,mul_comm]

end
end LaguerreDiscriminant
