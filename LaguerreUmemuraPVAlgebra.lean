module
public import LaguerreUmemuraRootSimple
@[expose] public section
namespace LaguerreDiscriminant
noncomputable section

/-- Algebraic elimination of the two shifted logarithmic derivatives of the
neighboring polynomials. The hypotheses are cleared log-product identities
and the sum of the actual mixed Toda equations. -/
theorem pvLog_from_fold {K : Type*} [Field K] [CharZero K]
    (z L L1 v v1 s d D r : K)
    (hz : z≠0) (hL : L≠0) (hK : 1-4*L^2≠0)
    (hs : z*(1-4*L^2)*s=2*d-4*r*L)
    (hv : (1-4*L^2)*v=4*L1)
    (he : -2*(L*v+z*L1*v+z*L*v1)=
      d*s-z*(s^2+v^2)/2-2*D*L+2*z*L^2) :
    v1 = -v/z+L*v^2+D/z-L+
      2*(d-2*r*L)*(2*d*L-r)/(z^2*(1-4*L^2)^2) := by
  generalize hkdef : 1-4*L^2=k at hs hv hK ⊢
  have hs' : s=(2*d-4*r*L)/(z*k) := by
    apply (eq_div_iff (mul_ne_zero hz hK)).2
    linear_combination hs
  have htmp : 2*z*L*v1 =
      -2*L*v+2*z*L^2*v^2+2*D*L-2*z*L^2+z*s^2/2-d*s := by
    have hv0 : (1-4*L^2)*v=4*L1 := by rwa [hkdef]
    linear_combination -he+z*v*hv0/2
  have hSexpr : z*s^2/2-d*s =
      4*L*(d-2*r*L)*(2*d*L-r)/(z*k^2) := by
    rw [hs']
    field_simp [hz,hK]
    rw [←hkdef]
    ring
  have htmp' : 2*z*L*v1 = -2*L*v+2*z*L^2*v^2+2*D*L-2*z*L^2+
      4*L*(d-2*r*L)*(2*d*L-r)/(z*k^2) := by
    linear_combination htmp+hSexpr
  apply mul_left_cancel₀ (show 2*z*L≠0 from mul_ne_zero (mul_ne_zero (by norm_num) hz) hL)
  rw [htmp']
  field_simp [hz,hK]
  ring

/-- Standard log-derivative form of fifth Painlevé, in the original
dependent variable, after the exact Möbius substitution. -/
theorem pvLog_mobius {K : Type*} [Field K] [CharZero K]
    (z L v v1 d D r : K)
    (hz : z≠0) (hm : 2*L-1≠0) (hp : 2*L+1≠0)
    (h : v1 = -v/z+L*v^2+D/z-L+
      2*(d-2*r*L)*(2*d*L-r)/(z^2*(1-4*L^2)^2)) :
    let q := (2*L+1)/(2*L-1)
    let α := (d-r)^2/8
    let β := -(d+r)^2/8
    v1 = -v/z+(1/2+1/(q-1))*v^2+D/z-(q+1)/(2*(q-1))+
      (q-1)^2*(α+β/q^2)/z^2 := by
  dsimp
  rw [h]
  have hq1 : (2*L+1)/(2*L-1)-1=2/(2*L-1) := by field_simp [hm]; ring
  rw [hq1]
  generalize hA : 2*L-1=A at hm ⊢
  generalize hB : 2*L+1=B at hp ⊢
  have hk : (1-4*L^2)^2=A^2*B^2 := by rw [←hA,←hB]; ring
  rw [hk]
  field_simp [hz,hm,hp]
  rw [←hA,←hB]
  ring

end
end LaguerreDiscriminant
