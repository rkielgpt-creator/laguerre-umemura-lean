module
public import LaguerreMasuda417
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

/-- Simultaneous reversal of the rows and columns, with sign reversal of
the argument, proves Masuda's exchange symmetry (4.11). -/
theorem masuda_exchange (m n : ℕ) (a z : ℂ) :
    (masudaMatrix n m a (-z)).det=(masudaMatrix m n a z).det := by
  let e : Fin (n+m) ≃ Fin (m+n) := Fin.revPerm.trans (finCongr (by omega))
  have he : masudaMatrix n m a (-z)=(masudaMatrix m n a z).submatrix e e := by
    ext i j
    have hi:=i.isLt
    have hj:=j.isLt
    simp only [masudaMatrix,Matrix.of_apply,Matrix.submatrix_apply,e,Equiv.trans_apply,
      finCongr_apply,Fin.val_cast,Fin.revPerm_apply,Fin.val_rev]
    split_ifs <;> simp_all
    all_goals try omega
    all_goals congr 2 <;> omega
  rw [he,Matrix.det_submatrix_equiv_self]

theorem masudaPolynomial_exchange (m n : ℕ) (r z : ℂ) :
    (masudaPolynomial n m r).eval (-z)=(masudaPolynomial m n r).eval z := by
  rw [masudaPolynomial_eval,masudaPolynomial_eval,masuda_exchange]

theorem masudaPolynomial_degree (m n : ℕ) (r : ℂ) :
    (masudaPolynomial m n r).natDegree=(m*(m+1)+n*(n+1))/2 := by
  rw [masudaPolynomial,Polynomial.natDegree_C_mul (inv_ne_zero (masudaBridgeFactor_ne _ _))]
  exact umemura_degree _ _ _

theorem masudaPolynomial_leading (m n : ℕ) (r : ℂ) :
    (masudaPolynomial m n r).leadingCoeff=(masudaBridgeFactor m n)⁻¹ := by
  rw [masudaPolynomial,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C]
  rw [(umemura_monic _ _ _).leadingCoeff,mul_one]

theorem masudaPolynomial_exchange_comp (m n : ℕ) (r : ℂ) :
    (masudaPolynomial n m r).comp (-Polynomial.X)=masudaPolynomial m n r := by
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_comp,Polynomial.eval_neg,Polynomial.eval_X,masudaPolynomial_exchange]

theorem masudaBridgeFactor_parity (m n : ℕ) :
    (masudaBridgeFactor n m)⁻¹*(-1:ℂ)^((m*(m+1)+n*(n+1))/2)=
      (masudaBridgeFactor m n)⁻¹ := by
  have he := congrArg Polynomial.leadingCoeff (masudaPolynomial_exchange_comp m n 0)
  rw [Polynomial.leadingCoeff_comp (by simp),masudaPolynomial_leading,masudaPolynomial_leading,
    Polynomial.leadingCoeff_neg,Polynomial.leadingCoeff_X,masudaPolynomial_degree] at he
  simpa [Nat.add_comm] using he

/-- Masuda's parameter-negation symmetry (4.12), derived from the exact
published parameter reflection and the leading coefficient of (4.11). -/
theorem masudaPolynomial_reflect_parameter (m n : ℕ) (r : ℂ) :
    masudaPolynomial n m (-r)=
      Polynomial.C ((-1:ℂ)^((m*(m+1)+n*(n+1))/2))*masudaPolynomial m n r := by
  have h := masudaBridgeFactor_parity n m
  rw [Nat.add_comm (n*(n+1)) (m*(m+1))] at h
  unfold masudaPolynomial
  rw [umemura_reflect n m]
  have hp : -(-(-r)-((n+m:ℕ):ℂ))-2*((n+m:ℕ):ℂ)=-r-(m+n:ℕ) := by
    push_cast
    ring
  rw [hp,←mul_assoc,←map_mul,show (-1:ℂ)^((m*(m+1)+n*(n+1))/2)*(masudaBridgeFactor m n)⁻¹=
      (masudaBridgeFactor n m)⁻¹ by rw [mul_comm]; exact h]

end
end LaguerreDiscriminant
