module
public import LaguerreVertex
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
variable {m n j : ℕ}

def minorCoefficient (j : ℕ) (q : ExponentList n (m+n)) : ℂ[X] :=
    (Matrix.of fun i k : Fin n => deformationCoefficient (m+k.val+1) j ((q.val i).val)).det

def vandermondeCoefficient (q : ExponentList n (m+n)) : ℂ :=
    (Matrix.vandermonde fun i : Fin n => ((q.val i).val:ℂ)).det

theorem minorCoefficient_order (q : ExponentList n (m+n)) (hj : j≤m+1) :
    minorCoefficient j q≠0 ∧ (minorCoefficient j q).rootMultiplicity 0=smallCount j q := by
  have h := coefficient_minor_order m n j hj (fun i => (q.val i).val)
    (fun a b hab => q.property hab) (fun k => Nat.le_of_lt_succ (q.val k).isLt)
  have he : minorCoefficient j q =
      (Matrix.of fun i k : Fin n => deformationCoefficient (m+i.val+1) j ((q.val k).val)).det := by
    unfold minorCoefficient
    rw [←Matrix.det_transpose]
    rfl
  rw [he]
  refine ⟨h.1,?_⟩
  rw [h.2]
  simp [smallCount,Finset.sum_ite,Finset.sum_const]

theorem vandermondeCoefficient_ne_zero (q : ExponentList n (m+n)) :
    vandermondeCoefficient q≠0 := by
  unfold vandermondeCoefficient
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro a b h
  apply q.property.injective
  apply Fin.ext
  exact Nat.cast_injective (R:=ℂ) h

theorem minimalList_xExponent {r : ℕ} (hrn : r≤n) (hrj : r≤j) (hj : j≤m+1) :
    xExponent (minimalList hrn hrj hj)=vertexExponent j n r := by
  unfold xExponent
  rw [minList_sum hrn hrj hj]
  omega

theorem minorCoefficient_coeff_zero (q : ExponentList n (m+n)) (hj : j≤m+1)
    {r : ℕ} (hr : r<smallCount j q) : (minorCoefficient j q).coeff r=0 := by
  have h := (minorCoefficient_order q hj).2
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree'] at h
  exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (by rw [h]; exact hr)

theorem minorCoefficient_coeff_nonzero (q : ExponentList n (m+n)) (hj : j≤m+1) :
    (minorCoefficient j q).coeff (smallCount j q)≠0 := by
  obtain ⟨hn,h⟩ := minorCoefficient_order q hj
  rw [Polynomial.rootMultiplicity_eq_natTrailingDegree'] at h
  rw [←h]
  exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hn

/-- Exact coefficient extraction from the Cauchy-Binet expansion. -/
theorem deformedWronskian_coeff (m n j e r : ℕ) :
    ((deformedWronskian m n j).coeff e).coeff r =
      ∑ q : ExponentList n (m+n),
      if xExponent q=e then vandermondeCoefficient q*(minorCoefficient j q).coeff r else 0 := by
  rw [deformedWronskian_expansion,Polynomial.finsetSum_coeff,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro q _
  simp only [xExponent,vandermondeCoefficient,minorCoefficient,Polynomial.coeff_mul_C,Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  split <;> simp_all [eq_comm]

/-- Every displayed Newton vertex in the first parameter regime has a
nonzero coefficient in the actual bivariate Wronskian, not just in the
individual coefficient minor. -/
theorem deformedWronskian_vertex_nonzero {r : ℕ} (hj : j≤m+1) (hrn : r≤n) (hrj : r≤j) :
    ((deformedWronskian m n j).coeff (vertexExponent j n r)).coeff r≠0 := by
  classical
  let q0 := minimalList hrn hrj hj
  have hq0 : smallCount j q0=r := minimalList_count hrn hrj hj
  have he0 : xExponent q0=vertexExponent j n r := minimalList_xExponent hrn hrj hj
  rw [deformedWronskian_coeff,Finset.sum_eq_single q0]
  · rw [if_pos he0]
    exact mul_ne_zero (vandermondeCoefficient_ne_zero q0) (by
      rw [←hq0]
      exact minorCoefficient_coeff_nonzero q0 hj)
  · intro q hq hne
    by_cases hx : xExponent q=vertexExponent j n r
    · rw [if_pos hx]
      have hrq : r<smallCount j q := by
        by_contra hnot
        have hle : smallCount j q≤r := by omega
        by_cases heq : smallCount j q=r
        · have huniq := exponent_eq_unique q hj (by rwa [heq])
          apply hne
          apply Subtype.ext
          funext i
          apply Fin.ext
          have hh := congrArg (fun x : ExponentList n (m+n) => (x.val i).val) huniq
          change (q.val i).val=minExponent j (smallCount j q) i.val at hh
          rw [heq] at hh
          exact hh
        · have hlt : smallCount j q<r := by omega
          have hstrict := vertexExponent_strict hlt hrn hrj
          have hge := exponent_ge_vertex q hj
          omega
      rw [minorCoefficient_coeff_zero q hj hrq,mul_zero]
    · rw [if_neg hx]
  · intro h
    exact (h (Finset.mem_univ q0)).elim

/-- No support in a row of the bivariate coefficient array lies to the left
of the predicted Newton boundary vertex, in the first regime. -/
theorem deformedWronskian_left_zero {r e : ℕ} (hj : j≤m+1) (hrn : r≤n) (hrj : r≤j)
    (he : e<vertexExponent j n r) :
    ((deformedWronskian m n j).coeff e).coeff r=0 := by
  rw [deformedWronskian_coeff]
  apply Finset.sum_eq_zero
  intro q _
  by_cases hx : xExponent q=e
  · rw [if_pos hx]
    have hrq : r<smallCount j q := by
      by_contra hnot
      have hle : smallCount j q≤r := by omega
      by_cases hr : smallCount j q=r
      · have hh := exponent_ge_vertex q hj
        rw [hr,hx] at hh
        omega
      · have hh := vertexExponent_strict (show smallCount j q<r by omega) hrn hrj
        have hg := exponent_ge_vertex q hj
        rw [hx] at hg
        omega
    rw [minorCoefficient_coeff_zero q hj hrq,mul_zero]
  · rw [if_neg hx]

end
end LaguerreDiscriminant
