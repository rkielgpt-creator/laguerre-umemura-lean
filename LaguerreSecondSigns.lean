module
public import LaguerreVertexSigns
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section

theorem negOne_pow_sq (k : ℕ) : (-1:ℂ)^k*(-1:ℂ)^k=1 := by
  rw [←mul_pow]
  norm_num

theorem negOne_pow_mod_two (k : ℕ) : (-1:ℂ)^k=(-1:ℂ)^(k%2) := by
  rw [←Nat.mod_add_div k 2,pow_add,pow_mul]
  norm_num

theorem reflected_coeff_sign (m n j e r : ℕ) (hn : 0<n) (hj : j ≤ m+n+1) :
    symmetryFactor m n * ((deformedWronskian m n j).coeff e).coeff r =
      (-1:ℂ)^(e+r)*((deformedWronskian (n-1) (m+1) (m+n+1-j)).coeff e).coeff r := by
  have hh := congrArg (fun P : BiPoly => (P.coeff e).coeff r) (deformedWronskian_reflect m n j hn hj)
  rw [reflectBi_coeff,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul] at hh
  rw [pow_add]
  exact hh.symm

theorem secondRegime_coefficient_ratio_alt_sign {m n j r : ℕ} (hn : 0<n)
    (hj1 : m+1<j) (hj2 : j ≤ m+n+1) (hr : 0<r)
    (hrn : r ≤ m+1) (hrj : r ≤ m+n+1-j) :
    ∃ z : ℂ, CPositive z ∧
      -(((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) r)).coeff r) /
        (((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) (r-1))).coeff (r-1)) =
          (-1:ℂ)^(m+1+r+edgeWidth (m+n+1-j) (m+1) r+1)*z := by
  let J := m+n+1-j
  let N := m+1
  let e0 := vertexExponent J N (r-1)
  let e1 := vertexExponent J N r
  let h := edgeWidth J N r
  let P := deformedWronskian m n j
  let Q := deformedWronskian (n-1) N J
  let p0 := (P.coeff e0).coeff (r-1)
  let p1 := (P.coeff e1).coeff r
  let q0 := (Q.coeff e0).coeff (r-1)
  let q1 := (Q.coeff e1).coeff r
  let c := symmetryFactor m n
  let s0 : ℂ := (-1)^(e0+(r-1))
  let s1 : ℂ := (-1)^(e1+r)
  have hc : c≠0 := symmetryFactor_ne_zero m n
  have h0 : c*p0=s0*q0 := reflected_coeff_sign m n j e0 (r-1) hn hj2
  have h1 : c*p1=s1*q1 := reflected_coeff_sign m n j e1 r hn hj2
  have hs0 : s0*s0=1 := negOne_pow_sq _
  have hs1 : s1*s1=1 := negOne_pow_sq _
  obtain ⟨z,hpos,hq⟩ := firstRegime_coefficient_ratio_sign
    (m:=n-1) (n:=N) (j:=J) (r:=r) (by unfold J;omega) hr hrn hrj
  change -q1/q0=(-1:ℂ)^(N+r)*z at hq
  have hnq : q0≠0 := deformedWronskian_vertex_nonzero (by unfold J;omega : J ≤ n-1+1)
    (by omega : r-1 ≤ N) (by omega : r-1 ≤ J)
  have hnp : p0≠0 := secondRegime_vertex_nonzero hn hj1 hj2 (by omega) (by omega)
  have hq' := (div_eq_iff hnq).mp hq
  have hdiff : e0=e1+h := vertexExponent_diff hr hrj hrn
  have hs : s0*s1=(-1:ℂ)^(h+1) := by
    unfold s0 s1
    rw [←pow_add,hdiff,show e1+h+(r-1)+(e1+r)=2*(e1+(r-1))+(h+1) by omega,pow_add,pow_mul]
    norm_num
  refine ⟨z,hpos,?_⟩
  change -p1/p0=(-1:ℂ)^(N+r+h+1)*z
  apply (div_eq_iff hnp).mpr
  apply mul_left_cancel₀ hc
  calc
    c*(-p1)=-(s1*q1) := by rw [mul_neg,h1]
    _ = s1*((-1:ℂ)^(N+r)*z*q0) := by rw [←hq']; ring
    _ = s1*((-1:ℂ)^(N+r)*z*(s0*(c*p0))) := by rw [h0,←mul_assoc s0 s0,hs0,one_mul]
    _ = ((-1:ℂ)^(N+r)*z*(s0*s1))*(c*p0) := by ring
    _ = c*((-1:ℂ)^(N+r+h+1)*z*p0) := by rw [hs,show N+r+h+1=(N+r)+(h+1) by omega,pow_add]; ring

/-- Exact second-regime coefficient phase in the paper's hook indexing. -/
theorem secondRegime_coefficient_ratio_sign {m n j r : ℕ} (hn : 0<n)
    (hj1 : m+1<j) (hj2 : j ≤ m+n+1) (hr : 0<r)
    (hrn : r ≤ m+1) (hrj : r ≤ m+n+1-j) :
    ∃ z : ℂ, CPositive z ∧
      -(((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) r)).coeff r) /
        (((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) (r-1))).coeff (r-1)) =
          (-1:ℂ)^(n+(j-m+r-1))*z := by
  obtain ⟨z,hpos,he⟩ := secondRegime_coefficient_ratio_alt_sign hn hj1 hj2 hr hrn hrj
  refine ⟨z,hpos,?_⟩
  rw [he]
  have hmod : (m+1+r+edgeWidth (m+n+1-j) (m+1) r+1)%2=(n+(j-m+r-1))%2 := by
    unfold edgeWidth
    omega
  rw [negOne_pow_mod_two (m+1+r+edgeWidth (m+n+1-j) (m+1) r+1),hmod,←negOne_pow_mod_two (n+(j-m+r-1))]

end
end LaguerreDiscriminant
