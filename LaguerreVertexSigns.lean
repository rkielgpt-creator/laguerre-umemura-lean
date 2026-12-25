module
public import LaguerreMinorSign
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
variable {m n j : ℕ}

theorem vertexCoeff_unique_term {r : ℕ} (hj : j ≤ m+1) (hrn : r ≤ n) (hrj : r ≤ j) :
    ((deformedWronskian m n j).coeff (vertexExponent j n r)).coeff r =
      vandermondeCoefficient (minimalList hrn hrj hj)*(minorCoefficient j (minimalList hrn hrj hj)).coeff r := by
  classical
  let q0 := minimalList hrn hrj hj
  have hq0 : smallCount j q0=r := minimalList_count hrn hrj hj
  have he0 : xExponent q0=vertexExponent j n r := minimalList_xExponent hrn hrj hj
  rw [deformedWronskian_coeff,Finset.sum_eq_single q0]
  · rw [if_pos he0]
  · intro q hq hne
    by_cases hx : xExponent q=vertexExponent j n r
    · rw [if_pos hx]
      have hrq : r<smallCount j q := by
        by_contra hnot
        have hle : smallCount j q ≤ r := by omega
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

def signContribution (j x : ℕ) : ℕ := x+(if x<j then j-x-1 else 0)
def vertexSignExponent (j n r : ℕ) : ℕ :=
  ∑ i∈range n,signContribution j (minExponent j r i)

theorem signExponent_minimalList {r : ℕ} (hj : j ≤ m+1) (hrn : r ≤ n) (hrj : r ≤ j) :
    minorSignExponent j (fun i : Fin n => ((minimalList hrn hrj hj).val i).val) =
      vertexSignExponent j n r := by
  unfold minorSignExponent vertexSignExponent signContribution
  rw [←Finset.sum_add_distrib]
  exact Fin.sum_univ_eq_sum_range (fun i => minExponent j r i+(if minExponent j r i<j then j-minExponent j r i-1 else 0)) n

theorem vertexCoeff_sign {r : ℕ} (hj : j ≤ m+1) (hrn : r ≤ n) (hrj : r ≤ j) :
    ∃ z : ℂ, CPositive z ∧
      ((deformedWronskian m n j).coeff (vertexExponent j n r)).coeff r =
        (-1:ℂ)^(vertexSignExponent j n r)*z := by
  let q0 := minimalList hrn hrj hj
  let q : Fin n→ℕ := fun i => (q0.val i).val
  have hm := coefficient_minor_sign m n j hj q (fun a b h => q0.property h)
    (fun i => Nat.le_of_lt_succ (q0.val i).isLt)
  obtain ⟨z,hz,he⟩ := hm
  have htran : minorCoefficient j q0 =
    (Matrix.of fun i k : Fin n => deformationCoefficient (m+i.val+1) j (q k)).det := by
    unfold minorCoefficient
    rw [←Matrix.det_transpose]
    rfl
  have hord := (minorCoefficient_order q0 hj).2
  rw [minimalList_count hrn hrj hj,Polynomial.rootMultiplicity_eq_natTrailingDegree'] at hord
  have hcoef : (minorCoefficient j q0).coeff r=(minorCoefficient j q0).trailingCoeff := by
    unfold Polynomial.trailingCoeff
    rw [hord]
  rw [vertexCoeff_unique_term hj hrn hrj,hcoef,htran,he,signExponent_minimalList hj hrn hrj]
  refine ⟨vandermondeCoefficient q0*z,?_,by ring⟩
  exact (vandermonde_nat_pos q (fun a b h => q0.property h)).mul hz

theorem signContribution_min_adjacent {j r i : ℕ} (hr : 0<r) (hrj : r ≤ j) :
    signContribution j (minExponent j (r-1) i)=
      signContribution j (minExponent j r i)+(if i<r-1 then 0 else 1) := by
  unfold signContribution minExponent
  by_cases h1 : i<r-1
  · simp [h1,show i<r by omega]
  · by_cases h2 : i<r
    · have he : i=r-1 := by omega
      rw [if_neg h1,if_pos h2,if_neg h1]
      have h3 : j+i-(r-1)=j := by omega
      rw [h3,if_neg (by omega : ¬j<j),if_pos (by omega : i<j)]
      omega
    · rw [if_neg h1,if_neg h2,if_neg h1]
      have h3 : ¬j+i-(r-1)<j := by omega
      have h4 : ¬j+i-r<j := by omega
      rw [if_neg h3,if_neg h4]
      omega

theorem sum_range_indicator_ge (n k : ℕ) :
    (∑ i∈range n,if i<k then 0 else 1)=n-k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    by_cases h : n<k
    · rw [if_pos h]; omega
    · rw [if_neg h]; omega

theorem vertexSignExponent_adjacent {r : ℕ} (hr : 0<r) (hrn : r ≤ n) (hrj : r ≤ j) :
    vertexSignExponent j n (r-1)=vertexSignExponent j n r+(n-r+1) := by
  unfold vertexSignExponent
  simp_rw [signContribution_min_adjacent hr hrj]
  rw [Finset.sum_add_distrib,sum_range_indicator_ge]
  omega

/-- Exact sign of the negative adjacent-vertex coefficient quotient in the
first regime: a positive real multiple of (-1)^(n+r). -/
theorem firstRegime_coefficient_ratio_sign {r : ℕ} (hj : j ≤ m+1)
    (hr : 0<r) (hrn : r ≤ n) (hrj : r ≤ j) :
    ∃ z : ℂ, CPositive z ∧
      -(((deformedWronskian m n j).coeff (vertexExponent j n r)).coeff r) /
        (((deformedWronskian m n j).coeff (vertexExponent j n (r-1))).coeff (r-1)) =
          (-1:ℂ)^(n+r)*z := by
  obtain ⟨a,ha,hea⟩ := vertexCoeff_sign hj (by omega : r-1 ≤ n) (by omega : r-1 ≤ j)
  obtain ⟨b,hb,heb⟩ := vertexCoeff_sign hj hrn hrj
  refine ⟨b*a⁻¹,hb.mul ha.inv,?_⟩
  rw [hea,heb,vertexSignExponent_adjacent hr hrn hrj,pow_add]
  have hsign (k : ℕ) : (-1:ℂ)^k * (-1:ℂ)^k=1 := by rw [←mul_pow]; norm_num
  have hpar : (-1:ℂ)^(n+r) * (-1:ℂ)^(n-r+1)=-1 := by
    rw [←pow_add,show n+r+(n-r+1)=2*n+1 by omega,pow_add,pow_mul]
    norm_num
  have ha' := ha.ne_zero
  have hs : (-1:ℂ)^(vertexSignExponent j n r)≠0 := pow_ne_zero _ (by norm_num)
  have hs' : (-1:ℂ)^(n-r+1)≠0 := pow_ne_zero _ (by norm_num)
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero hs hs') ha')).mpr
  calc
    _ = -( (-1:ℂ)^(vertexSignExponent j n r)*b) := rfl
    _ = ((-1:ℂ)^(n+r)*(b*a⁻¹))*(((-1:ℂ)^(vertexSignExponent j n r)*(-1:ℂ)^(n-r+1))*a) := by
      rw [show ((-1:ℂ)^(n+r)*(b*a⁻¹))*(((-1:ℂ)^(vertexSignExponent j n r)*(-1:ℂ)^(n-r+1))*a) =
        ((-1:ℂ)^(n+r)*(-1:ℂ)^(n-r+1))*((-1:ℂ)^(vertexSignExponent j n r))*b*(a⁻¹*a) by ring,
        hpar,inv_mul_cancel₀ ha']
      ring

end
end LaguerreDiscriminant
