module
public import LaguerreLocalDiscriminant
public import LaguerreClusterArithmetic
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem comp_power_order (p : ℂ[X]) (L : ℕ) (hL : 0<L) (hp : p≠0) :
    (p.comp (X^L)).natTrailingDegree=L*p.natTrailingDegree ∧ p.comp (X^L)≠0 := by
  let m := p.natTrailingDegree
  have hd : (X:ℂ[X])^m∣p := by
    apply Polynomial.X_pow_dvd_iff.mpr
    intro i hi
    exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi
  obtain ⟨Q,hQ⟩ := hd
  have hQ0 : Q.coeff 0≠0 := by
    have hh := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp
    rw [show p.natTrailingDegree=m by rfl,hQ] at hh
    have hcoef := Polynomial.coeff_X_pow_mul Q m 0
    simp only [zero_add] at hcoef
    rwa [hcoef] at hh
  have hq0 : (Q.comp (X^L)).coeff 0≠0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,
      zero_pow (Nat.ne_of_gt hL),←Polynomial.coeff_zero_eq_eval_zero]
    exact hQ0
  have hqn : Q.comp (X^L)≠0 := by intro h; rw [h,Polynomial.coeff_zero] at hq0; exact hq0 rfl
  have he : p.comp (X^L) = (X:ℂ[X])^(L*m)*Q.comp (X^L) := by
    rw [hQ,Polynomial.mul_comp,Polynomial.pow_comp,Polynomial.X_comp,←pow_mul]
  constructor
  · rw [he,Polynomial.natTrailingDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hqn,
      Polynomial.natTrailingDegree_X_pow,Polynomial.natTrailingDegree_eq_zero.mpr (Or.inr hq0),add_zero]
  · rw [he]
    exact mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hqn

theorem ramified_shift_order (p : ℂ[X]) (c : ℂ) (L : ℕ) (hL : 0<L) (hp : p≠0) :
    (p.comp (X^L+Polynomial.C c)).rootMultiplicity 0=L*p.rootMultiplicity c ∧
      p.comp (X^L+Polynomial.C c)≠0 := by
  have ht : p.comp (X+Polynomial.C c)≠0 := fun h=>
    hp (Polynomial.comp_X_add_C_eq_zero_iff.mp h)
  have hh := comp_power_order (p.comp (X+Polynomial.C c)) L hL ht
  rw [Polynomial.comp_assoc,Polynomial.add_comp,Polynomial.X_comp,Polynomial.C_comp] at hh
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree',Polynomial.rootMultiplicity_eq_natTrailingDegree]
  exact hh

def localOrderNat (J N : ℕ) : ℕ :=
  (∑ k : Fin (min J N), (2*k.val+1)*edgeWidth J N (k.val+1))-min J N

theorem laguerreResultant_local_lower_of_groups {m n j J N : ℕ} (hn : 0<n)
    (hgroups : actualOriginGroups m n j J N) :
    localOrderNat J N  ≤  (laguerreResultantBi m n).rootMultiplicity (-(j:ℂ)) := by
  classical
  obtain ⟨S,L,v,hL,hcard,hdvd,htot,hdata,hevent⟩ := hgroups
  let I := Σ k, (S k : Type)
  let H : Fin (min J N)→ℕ := fun k => edgeWidth J N (k.val+1)
  let q : I→ℕ := fun i => L/H i.1
  let D := laguerreResultantBi m n
  let F := liftParameter (deformedWronskian m n 0) L (j:ℂ)
  let P := D.comp (X^L+Polynomial.C (-(j:ℂ)))
  let d := n*(m+1)
  have hspec (t : ℂ) : F.map (evalC0 t)=laguerreT m n (t^L-j-n) := by
    unfold F
    rw [liftParameter_specialize,deformedWronskian_specialize_T]
    rw [show (t^L-(j:ℂ))-(0:ℕ)-n=t^L-j-n by norm_num]
  have hdegree (t : ℂ) : (F.map (evalC0 t)).natDegree=d := by
    rw [hspec,laguerreT_degree]
  have hnonzero (t : ℂ) : F.map (evalC0 t)≠0 := by
    intro hz
    have hh := hdegree t
    rw [hz,Polynomial.natDegree_zero] at hh
    have hpos : 0<d := Nat.mul_pos hn (by omega)
    omega
  have hE : ∀ᶠ t in 𝓝[≠] (0:ℂ), (F.map (evalC0 t)).natDegree=d ∧
      F.map (evalC0 t)≠0 ∧
      (∀ i,(F.map (evalC0 t)).eval (t^(q i)*v i t)=0) ∧
      Function.Injective (fun i=>t^(q i)*v i t) := by
    filter_upwards [hevent] with t ht
    exact ⟨hdegree t,hnonzero t,by simpa [hspec, q,H] using ht.1,ht.2⟩
  obtain ⟨G,hGc,hfactor⟩ := cluster_resultant_continuous_factor F d q v (fun i=>(hdata i).2.1) hE
  have hval (t : ℂ) : evalC0 t (F.resultant F.derivative d (d-1)) = P.eval t := by
    rw [←Polynomial.resultant_map_map,←Polynomial.derivative_map,hspec]
    unfold P D
    rw [Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
      show t^L+-(j:ℂ)=t^L-j by ring,laguerreResultantBi_eval]
    unfold derivativeResultant
    rw [laguerreT_degree]
  have hfact : ∀ᶠ t in 𝓝[≠] (0:ℂ), P.eval t=t^(clusterOrder q)*G t :=
    hfactor.mono (fun t ht=>by simpa only [hval] using ht)
  have hnD : D≠0 := laguerreResultantBi_ne_zero m n hn
  have hP := ramified_shift_order D (-(j:ℂ)) L hL hnD
  have hbound := polynomial_order_of_continuous_factor P hP.2 (clusterOrder q) G hGc hfact
  have hHpos (k : Fin (min J N)) : 0<H k := edgeWidth_pos
    (by have := k.isLt;omega) (by have := k.isLt;omega)
  have hHanti : Antitone H := by
    intro k l hk
    unfold H edgeWidth
    have hh : k.val ≤ l.val := hk
    omega
  have hcalc := sigma_clusterOrder H S hcard hHpos hHanti hdvd hL
  change clusterOrder q=L*localOrderNat J N at hcalc
  have hP_eq : P.rootMultiplicity 0=L*D.rootMultiplicity (-(j:ℂ)) := hP.1
  rw [hcalc,hP_eq] at hbound
  exact Nat.le_of_mul_le_mul_left hbound hL

theorem laguerre_firstRegime_order_lower {m n j : ℕ} (hn : 0<n) (hj : j ≤ m+1) :
    localOrderNat j n  ≤  (laguerreResultantBi m n).rootMultiplicity (-(j:ℂ)) :=
    laguerreResultant_local_lower_of_groups hn (actual_firstRegime_groups hj)

theorem laguerre_secondRegime_order_lower {m n j : ℕ} (hn : 0<n) (hj1 : m+1<j) (hj2 : j ≤ m+n+1) :
    localOrderNat (m+n+1-j) (m+1)  ≤  (laguerreResultantBi m n).rootMultiplicity (-(j:ℂ)) :=
    laguerreResultant_local_lower_of_groups hn (actual_secondRegime_groups hn hj1 hj2)

end
end LaguerreDiscriminant
