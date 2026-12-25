module
public import LaguerreMasudaMinor
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

def masudaBridgeFactor (m n : ℕ) : ℂ :=
  umemuraUniversalFactor n m/masudaUniversalSign n m

theorem masudaUniversalSign_ne (m n : ℕ) : masudaUniversalSign m n≠0 := by
  unfold masudaUniversalSign
  exact_mod_cast Units.ne_zero _

theorem masudaBridgeFactor_ne (m n : ℕ) : masudaBridgeFactor m n≠0 := by
  exact div_ne_zero (umemuraUniversalFactor_ne _ _) (masudaUniversalSign_ne _ _)

/-- Exact parameter dictionary from the normalized published Umemura
Wronskian to the literal Masuda universal-character determinant, keeping the
explicit scalar normalization and permutation sign visible. -/
theorem umemura_masuda_bridge (m n : ℕ) (a z : ℂ) (hk : 0<m+n) :
    (umemura m n a).eval z = masudaBridgeFactor m n *
      (masudaMatrix m n (-a-(m+n:ℕ)-1) z).det := by
  rw [umemura_reflect,umemura_eq_universal,Polynomial.eval_mul,Polynomial.eval_C]
  have hparam : -a-2*((m+n:ℕ):ℂ)+(n+m-1:ℕ) = -a-(m+n:ℕ)-1 := by
    push_cast [Nat.cast_sub (by omega : 1≤n+m)]
    ring
  rw [hparam,masuda_universal_det]
  unfold masudaBridgeFactor
  field_simp [masudaUniversalSign_ne n m]

theorem umemura_masuda_bridge_all (m n : ℕ) (a z : ℂ) :
    (umemura m n a).eval z = masudaBridgeFactor m n *
      (masudaMatrix m n (-a-(m+n:ℕ)-1) z).det := by
  by_cases h : 0<m+n
  · exact umemura_masuda_bridge m n a z h
  · obtain ⟨rfl,rfl⟩ : m=0 ∧ n=0 := by omega
    simp [umemura,umemuraNormalization,umemuraMatrix,masudaBridgeFactor,umemuraUniversalFactor,
      universalColumnFactor,universalRowMatrix,masudaUniversalSign,masudaRowPermutation,masudaMatrix]
    have hr : (Fin.revPerm : Equiv.Perm (Fin 0)) = 1 := by
      ext i
      exact i.elim0
    have hs : Equiv.sumComm (Fin 0) (Fin 0)=(1:Equiv.Perm (Fin 0⊕Fin 0)) := by
      ext i
      rcases i with i|i <;> exact i.elim0
    rw [hr,hs]
    simp

/-- The exact unnormalized Masuda polynomial represented by our original
published Wronskian, in their generating parameter r. -/
def masudaPolynomial (m n : ℕ) (r : ℂ) : ℂ[X] :=
  Polynomial.C ((masudaBridgeFactor m n)⁻¹) * umemura m n (-r-(m+n:ℕ))

theorem masudaPolynomial_eval (m n : ℕ) (r z : ℂ) :
    (masudaPolynomial m n r).eval z = (masudaMatrix m n (r-1) z).det := by
  rw [masudaPolynomial,Polynomial.eval_mul,Polynomial.eval_C,umemura_masuda_bridge_all]
  rw [show -(-r-((m+n:ℕ):ℂ))-(m+n:ℕ)-1=r-1 by ring,←mul_assoc,
    inv_mul_cancel₀ (masudaBridgeFactor_ne _ _),one_mul]

theorem masudaPolynomial_bilinear_416 (m n : ℕ) (r : ℂ) :
    masudaPolynomial (m+1) (n+2) (r+1)*masudaPolynomial m n r =
      masudaPolynomial m (n+2) r*masudaPolynomial (m+1) n (r+1) +
      masudaPolynomial m (n+1) (r+1)*masudaPolynomial (m+1) (n+1) r := by
  apply Polynomial.funext
  intro z
  simp only [Polynomial.eval_mul,Polynomial.eval_add,masudaPolynomial_eval,
    add_sub_cancel_right]
  have h:=masuda_bilinear_416 m n (r-1) z
  rw [show r-1+1=r by ring] at h
  exact h

end
end LaguerreDiscriminant
