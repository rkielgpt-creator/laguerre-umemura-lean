module
public import LaguerreSpecialization
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section

theorem vertexExponent_int {j n r : ℕ} (hrj : r≤j) (hrn : r≤n) :
    (vertexExponent j n r:ℤ) = ((j:ℤ)-r)*((n:ℤ)-r) := by
  unfold vertexExponent
  push_cast [Nat.cast_sub hrj,Nat.cast_sub hrn]
  rfl

def edgeWeight (j n k : ℕ) : ℤ := (j:ℤ)+n+1-2*k

theorem edgeWeight_pos {j n k : ℕ} (hkj : k≤j) (hkn : k≤n) :
    0<edgeWeight j n k := by
  unfold edgeWeight
  omega

theorem vertexWeight_difference {j n k r : ℕ} (hkj : k≤j) (hkn : k≤n)
    (hrj : r≤j) (hrn : r≤n) :
    ((vertexExponent j n r:ℤ)+edgeWeight j n k*r)-
      ((vertexExponent j n k:ℤ)+edgeWeight j n k*k) =
        ((r:ℤ)-k)*((r:ℤ)-k+1) := by
  rw [vertexExponent_int hrj hrn,vertexExponent_int hkj hkn]
  unfold edgeWeight
  ring

theorem vertexWeight_ge {j n k r : ℕ} (hkj : k≤j) (hkn : k≤n)
    (hrj : r≤j) (hrn : r≤n) :
    (vertexExponent j n k:ℤ)+edgeWeight j n k*k ≤
      (vertexExponent j n r:ℤ)+edgeWeight j n k*r := by
  have h := vertexWeight_difference hkj hkn hrj hrn
  have hp : 0≤((r:ℤ)-k)*((r:ℤ)-k+1) := by
    by_cases hkr : k≤r
    · apply mul_nonneg <;> omega
    · apply mul_nonneg_of_nonpos_of_nonpos <;> omega
  omega

theorem vertexWeight_eq_iff {j n k r : ℕ} (hkj : k≤j) (hkn : k≤n)
    (hrj : r≤j) (hrn : r≤n) :
    (vertexExponent j n r:ℤ)+edgeWeight j n k*r =
      (vertexExponent j n k:ℤ)+edgeWeight j n k*k ↔ r=k ∨ r+1=k := by
  have h := vertexWeight_difference hkj hkn hrj hrn
  constructor
  · intro he
    rw [he,sub_self] at h
    have hh := mul_eq_zero.mp h.symm
    omega
  · intro he
    have hz : ((r:ℤ)-k)*((r:ℤ)-k+1)=0 := by
      rcases he with he|he
      · subst r; simp
      · rw [show (r:ℤ)-k+1=0 by omega,mul_zero]
    omega

/-- The lower Newton edge of slope determined by k: among nonzero
coefficients exactly its two adjacent vertices may have minimum weight. -/
theorem deformedWronskian_edge_support {m n j k e r : ℕ} (hj : j≤m+1)
    (hk : 0<k) (hkj : k≤j) (hkn : k≤n)
    (hne : ((deformedWronskian m n j).coeff e).coeff r≠0) :
    ((vertexExponent j n k:ℤ)+edgeWeight j n k*k ≤ (e:ℤ)+edgeWeight j n k*r) ∧
    ((vertexExponent j n k:ℤ)+edgeWeight j n k*k = (e:ℤ)+edgeWeight j n k*r ↔
      (r=k ∨ r+1=k) ∧ e=vertexExponent j n r) := by
  by_cases hr : r≤min j n
  · have hrj : r≤j := le_trans hr (min_le_left _ _)
    have hrn : r≤n := le_trans hr (min_le_right _ _)
    have he : vertexExponent j n r≤e := by
      by_contra hn
      exact hne (deformedWronskian_left_zero hj hrn hrj (by omega))
    have hv := vertexWeight_ge hkj hkn hrj hrn
    have hcast : (vertexExponent j n r:ℤ)≤e := by omega
    constructor
    · omega
    · constructor
      · intro h
        have heq : (vertexExponent j n r:ℤ)+edgeWeight j n k*r =
          (vertexExponent j n k:ℤ)+edgeWeight j n k*k := by omega
        exact ⟨(vertexWeight_eq_iff hkj hkn hrj hrn).mp heq,by omega⟩
      · rintro ⟨h,heq⟩
        have hw := (vertexWeight_eq_iff hkj hkn hrj hrn).mpr h
        rw [heq]
        exact hw.symm
  · let s := min j n
    have hsj : s≤j := min_le_left _ _
    have hsn : s≤n := min_le_right _ _
    have hks : k≤s := le_min hkj hkn
    have hsr : s<r := by unfold s; omega
    have he0 : vertexExponent j n s=0 := by
      unfold vertexExponent s
      rcases le_total j n with h|h
      · rw [min_eq_left h,Nat.sub_self,zero_mul]
      · rw [min_eq_right h,Nat.sub_self,mul_zero]
    have hv := vertexWeight_ge hkj hkn hsj hsn
    rw [he0] at hv
    have hp := edgeWeight_pos hkj hkn
    have hh : edgeWeight j n k*(s:ℤ) < edgeWeight j n k*(r:ℤ) :=
      mul_lt_mul_of_pos_left (by omega) hp
    constructor
    · omega
    · constructor
      · intro he; omega
      · rintro ⟨he,_⟩; omega

/-- First-regime origin multiplicity of the actual one-variable Hankel determinant. -/
theorem laguerreT_origin_multiplicity {m n j : ℕ} (hj : j≤m+1) :
    (laguerreT m n (-(j:ℂ)-n)).rootMultiplicity 0 = j*n := by
  rw [←zero_sub (j:ℂ),←deformedWronskian_specialize_T m n j 0,Polynomial.rootMultiplicity_eq_natTrailingDegree']
  have hn : ((deformedWronskian m n j).map (Polynomial.evalRingHom 0)).coeff (j*n)≠0 := by
    rw [Polynomial.coeff_map,Polynomial.coe_evalRingHom,←Polynomial.coeff_zero_eq_eval_zero]
    have hh := deformedWronskian_vertex_nonzero (r:=0) (n:=n) hj (Nat.zero_le n) (Nat.zero_le j)
    simpa [vertexExponent] using hh
  apply le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hn)
  by_contra h
  have hlt : ((deformedWronskian m n j).map (Polynomial.evalRingHom 0)).natTrailingDegree<j*n := by omega
  have hp : (deformedWronskian m n j).map (Polynomial.evalRingHom 0)≠0 := by
    intro h; rw [h,Polynomial.coeff_zero] at hn; exact hn rfl
  have hc := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp
  rw [Polynomial.coeff_map,Polynomial.coe_evalRingHom,←Polynomial.coeff_zero_eq_eval_zero] at hc
  exact hc (deformedWronskian_left_zero (r:=0) hj (Nat.zero_le n) (Nat.zero_le j) (by simpa [vertexExponent] using hlt))

end
end LaguerreDiscriminant
