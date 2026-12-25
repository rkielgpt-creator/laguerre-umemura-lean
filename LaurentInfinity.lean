module
public import PainlevePolynomial
public import LaguerrePolynomial
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial HahnSeries PainleveV
noncomputable section

/-- View a polynomial at infinity in the local parameter t=1/z. -/
def infinityExpansion : ℂ[X] →+* LS :=
    Polynomial.eval₂RingHom HahnSeries.C (HahnSeries.single (-1:ℤ) (1:ℂ))

theorem infinityExpansion_monomial (i : ℕ) (a : ℂ) :
    infinityExpansion (monomial i a)=HahnSeries.single (-(i:ℤ)) a := by
  unfold infinityExpansion
  rw [Polynomial.coe_eval₂RingHom,Polynomial.eval₂_monomial]
  simp [HahnSeries.C_apply,HahnSeries.single_pow,HahnSeries.single_mul_single,nsmul_eq_mul]

theorem infinityExpansion_coeff (p : ℂ[X]) (j : ℤ) :
    (infinityExpansion p).coeff j=if j≤0 then p.coeff (-j).toNat else 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add,HahnSeries.coeff_add,hp,hq]
    by_cases h : j≤0 <;> simp [h,Polynomial.coeff_add]
  | monomial i a =>
    rw [infinityExpansion_monomial]
    by_cases h : j≤0
    · have he : (j=-(i:ℤ)) ↔ (-j).toNat=i := by omega
      simp [HahnSeries.coeff_single,Polynomial.coeff_monomial,h,he,eq_comm]
    · have he : j≠-(i:ℤ) := by omega
      simp [HahnSeries.coeff_single,h,he]

theorem infinityExpansion_bound (p : ℂ[X]) {D : ℕ} (hd : p.natDegree≤D) :
    Bound (infinityExpansion p) (-(D:ℤ)) := by
  apply bound_of_coeff
  intro j hj
  rw [infinityExpansion_coeff,if_pos (by omega)]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  omega

theorem infinityExpansion_lead (p : ℂ[X]) (hp : p≠0) :
    Lead (infinityExpansion p) (-(p.natDegree:ℤ)) p.leadingCoeff := by
  apply lead_of_coeff (infinityExpansion_bound p (le_refl _))
  · rw [infinityExpansion_coeff,if_pos (by omega)]
    rw [show (-(-(p.natDegree:ℤ))).toNat=p.natDegree by simp]
    rfl
  · exact Polynomial.leadingCoeff_ne_zero.mpr hp

end
end LaguerreDiscriminant
