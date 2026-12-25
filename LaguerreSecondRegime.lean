module
public import LaguerreNewtonEdges
public import LaguerreSymmetry
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section

def reflectBi (P : BiPoly) : BiPoly :=
  (P.map (Polynomial.compRingHom (-X))).comp (-X)

theorem biPoly_ext_eval {P Q : BiPoly}
    (h : ∀ δ z : ℂ, (P.map (Polynomial.evalRingHom δ)).eval z =
      (Q.map (Polynomial.evalRingHom δ)).eval z) : P=Q := by
  apply Polynomial.ext
  intro e
  apply Polynomial.funext
  intro δ
  have hp : P.map (Polynomial.evalRingHom δ)=Q.map (Polynomial.evalRingHom δ) :=
    Polynomial.funext (h δ)
  have hh := congrArg (fun p : ℂ[X] => p.coeff e) hp
  simpa [Polynomial.coeff_map] using hh

theorem reflectBi_eval (P : BiPoly) (δ z : ℂ) :
    ((reflectBi P).map (Polynomial.evalRingHom δ)).eval z =
    (P.map (Polynomial.evalRingHom (-δ))).eval (-z) := by
  unfold reflectBi
  rw [Polynomial.map_comp,Polynomial.eval_comp]
  simp only [Polynomial.map_neg,Polynomial.map_X,Polynomial.eval_neg,Polynomial.eval_X]
  congr 1
  apply Polynomial.ext
  intro e
  simp [Polynomial.coeff_map,Polynomial.eval_comp]

theorem reflectBi_coeff (P : BiPoly) (e r : ℕ) :
    ((reflectBi P).coeff e).coeff r=(-1:ℂ)^e*(-1:ℂ)^r*(P.coeff e).coeff r := by
  unfold reflectBi
  rw [show (-X:BiPoly)=Polynomial.C (-1)*X by rw [Polynomial.C_neg,Polynomial.C_1]; ring,Polynomial.comp_C_mul_X_coeff,
    Polynomial.coeff_map,Polynomial.coe_compRingHom_apply]
  rw [show ((-1:ℂ[X])^e)=Polynomial.C ((-1:ℂ)^e) by simp,Polynomial.coeff_mul_C]
  rw [show (-X:ℂ[X])=Polynomial.C (-1)*X by rw [Polynomial.C_neg,Polynomial.C_1]; ring,Polynomial.comp_C_mul_X_coeff]
  ring

/-- Both parameter and variable are reflected by rectangle transposition.
The nonzero factor is independent of δ and z. -/
theorem deformedWronskian_reflect (m n j : ℕ) (hn : 0<n) (hj : j≤m+n+1) :
    reflectBi (deformedWronskian (n-1) (m+1) (m+n+1-j)) =
      Polynomial.C (Polynomial.C (symmetryFactor m n))*deformedWronskian m n j := by
  apply biPoly_ext_eval
  intro δ z
  rw [reflectBi_eval,deformedWronskian_specialize_T]
  simp only [Polynomial.map_mul,Polynomial.map_C,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.coe_evalRingHom]
  rw [deformedWronskian_specialize_T]
  have hh := laguerreT_eval_symmetry m n hn (δ-j-n) z
  rw [show -δ-(m+n+1-j:ℕ)-(m+1:ℕ)=-(δ-(j:ℂ)-n)-2*((n+m+1:ℕ):ℂ) by
    push_cast [Nat.cast_sub hj]; ring]
  simpa using hh

theorem secondRegime_coeff_nonzero_iff (m n j e r : ℕ) (hn : 0<n) (hj : j≤m+n+1) :
    ((deformedWronskian m n j).coeff e).coeff r≠0 ↔
      ((deformedWronskian (n-1) (m+1) (m+n+1-j)).coeff e).coeff r≠0 := by
  have hh := congrArg (fun P : BiPoly => (P.coeff e).coeff r)
    (deformedWronskian_reflect m n j hn hj)
  rw [reflectBi_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul] at hh
  have hf := symmetryFactor_ne_zero m n
  have hs : (-1:ℂ)^e*(-1:ℂ)^r≠0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  constructor
  · intro h hzero
    rw [hzero,mul_zero] at hh
    exact mul_ne_zero hf h hh.symm
  · intro h hzero
    rw [hzero,mul_zero] at hh
    exact mul_ne_zero hs h hh

theorem secondRegime_vertex_nonzero {m n j r : ℕ} (hn : 0<n) (hj1 : m+1<j)
    (hj2 : j≤m+n+1) (hrn : r≤m+1) (hrj : r≤m+n+1-j) :
    ((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) r)).coeff r≠0 := by
  apply (secondRegime_coeff_nonzero_iff _ _ _ _ _ hn hj2).mpr
  exact deformedWronskian_vertex_nonzero (by omega : m+n+1-j≤n-1+1) hrn hrj

theorem secondRegime_left_zero {m n j e r : ℕ} (hn : 0<n) (hj1 : m+1<j)
    (hj2 : j≤m+n+1) (hrn : r≤m+1) (hrj : r≤m+n+1-j)
    (he : e<vertexExponent (m+n+1-j) (m+1) r) :
    ((deformedWronskian m n j).coeff e).coeff r=0 := by
  by_contra h
  apply (secondRegime_coeff_nonzero_iff _ _ _ _ _ hn hj2).mp h
  exact deformedWronskian_left_zero (by omega : m+n+1-j≤n-1+1) hrn hrj he

theorem secondRegime_edge_support {m n j k e r : ℕ} (hn : 0<n)
    (hj1 : m+1<j) (hj2 : j≤m+n+1) (hk : 0<k)
    (hkj : k≤m+n+1-j) (hkn : k≤m+1)
    (hne : ((deformedWronskian m n j).coeff e).coeff r≠0) :
    ((vertexExponent (m+n+1-j) (m+1) k:ℤ)+edgeWeight (m+n+1-j) (m+1) k*k ≤
      (e:ℤ)+edgeWeight (m+n+1-j) (m+1) k*r) ∧
    ((vertexExponent (m+n+1-j) (m+1) k:ℤ)+edgeWeight (m+n+1-j) (m+1) k*k =
      (e:ℤ)+edgeWeight (m+n+1-j) (m+1) k*r ↔
      (r=k ∨ r+1=k) ∧ e=vertexExponent (m+n+1-j) (m+1) r) := by
  have hh := (secondRegime_coeff_nonzero_iff _ _ _ _ _ hn hj2).mp hne
  exact deformedWronskian_edge_support (by omega : m+n+1-j≤n-1+1) hk hkj hkn hh

theorem secondRegime_origin_multiplicity {m n j : ℕ} (hn : 0<n) (hj1 : m+1<j)
    (hj2 : j≤m+n+1) :
    (laguerreT m n (-(j:ℂ)-n)).rootMultiplicity 0 = (m+n+1-j)*(m+1) := by
  rw [←zero_sub (j:ℂ),←deformedWronskian_specialize_T m n j 0,Polynomial.rootMultiplicity_eq_natTrailingDegree']
  let d := (m+n+1-j)*(m+1)
  have hne : ((deformedWronskian m n j).map (Polynomial.evalRingHom 0)).coeff d≠0 := by
    rw [Polynomial.coeff_map,Polynomial.coe_evalRingHom,←Polynomial.coeff_zero_eq_eval_zero]
    have hh := secondRegime_vertex_nonzero (r:=0) hn hj1 hj2 (Nat.zero_le _) (Nat.zero_le _)
    simpa [d,vertexExponent] using hh
  apply le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hne)
  by_contra h
  have hlt : ((deformedWronskian m n j).map (Polynomial.evalRingHom 0)).natTrailingDegree<d := by omega
  have hp : (deformedWronskian m n j).map (Polynomial.evalRingHom 0)≠0 := by
    intro h; rw [h,Polynomial.coeff_zero] at hne; exact hne rfl
  have hc := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp
  rw [Polynomial.coeff_map,Polynomial.coe_evalRingHom,←Polynomial.coeff_zero_eq_eval_zero] at hc
  exact hc (secondRegime_left_zero (r:=0) hn hj1 hj2 (Nat.zero_le _) (Nat.zero_le _) (by simpa [d,vertexExponent] using hlt))

/-- The exceptional-parameter origin multiplicity is exact in both regimes. -/
theorem laguerreT_origin_multiplicity_all {m n j : ℕ} (hn : 0<n) (hj : j≤m+n+1) :
    (laguerreT m n (-(j:ℂ)-n)).rootMultiplicity 0 =
      min (j*n) ((m+1)*(m+n+1-j)) := by
  by_cases h : j≤m+1
  · rw [laguerreT_origin_multiplicity h,min_eq_left]
    have hh : m+n+1-j=n+(m+1-j) := by omega
    rw [hh,Nat.mul_add]
    exact le_trans (Nat.mul_le_mul_right n h) (Nat.le_add_right _ _)
  · have hh : m+n+1-j≤n := by omega
    have hmin : (m+1)*(m+n+1-j) ≤ j*n :=
      le_trans (Nat.mul_le_mul_left (m+1) hh) (Nat.mul_le_mul_right n (by omega))
    rw [secondRegime_origin_multiplicity hn (by omega) hj,min_eq_right hmin]
    exact mul_comm _ _

end
end LaguerreDiscriminant
