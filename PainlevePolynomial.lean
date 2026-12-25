module
public import PainleveResidue
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.PowerSeries.Basic
@[expose] public section
namespace PainleveV
open Polynomial
noncomputable section

/-- Laurent expansion of a polynomial in the translated coordinate t=z-z₀. -/
def localPoly (p : ℂ[X]) (z0 : ℂ) : LS :=
  (((p.comp (X+Polynomial.C z0) : ℂ[X]) : PowerSeries ℂ) : LS)

theorem polynomialExpansion_lead (p : ℂ[X]) (hp : p≠0) :
    Lead ((p : PowerSeries ℂ) : LS) (p.natTrailingDegree:ℤ)
      (p.coeff p.natTrailingDegree) := by
  apply lead_of_coeff
  · apply bound_of_coeff
    intro j hj
    rw [PowerSeries.coeff_coe]
    by_cases hneg : j<0
    · simp [hneg]
    · simp only [if_neg hneg,Polynomial.coeff_coe]
      apply Polynomial.coeff_eq_zero_of_lt_natTrailingDegree
      omega
  · rw [LaurentSeries.coeff_coe_powerSeries,Polynomial.coeff_coe]
  · exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr hp

/-- The actual polynomial multiplicity conclusion for any polynomial whose
translated logarithmic derivative plus a regular term satisfies the sigma
equation.  No finite-index test or multiplicity assumption is used. -/
theorem polynomial_nonzero_root_simple (p : ℂ[X]) (hp : p≠0)
    {z0 ν1 ν2 ν3 : ℂ} (hz : z0≠0) (hroot : p.IsRoot z0)
    (reg : LS) (hregular : Bound reg 0)
    (hsigma : SigmaEq (z z0*deriv (localPoly p z0)/localPoly p z0+reg) z0 ν1 ν2 ν3) :
    p.rootMultiplicity z0=1 := by
  let g := p.comp (X+Polynomial.C z0)
  have hg : g≠0 := by
    exact fun h => hp ((comp_X_add_C_eq_zero_iff).mp h)
  have hmul : p.rootMultiplicity z0=g.natTrailingDegree := rootMultiplicity_eq_natTrailingDegree
  have hpos : 0<p.rootMultiplicity z0 := (rootMultiplicity_pos hp).mpr hroot
  have hlead := polynomialExpansion_lead g hg
  have hpos' : 0<g.natTrailingDegree := by rwa [←hmul]
  have hc : g.coeff g.natTrailingDegree≠0 := coeff_natTrailingDegree_ne_zero.mpr hg
  have hs := logarithmic_root_simple (p:=localPoly p z0) (q:=(g.natTrailingDegree:ℤ)) hz hc (by exact_mod_cast hpos') hlead hregular hsigma
  rw [hmul]
  exact_mod_cast hs

end
end PainleveV
