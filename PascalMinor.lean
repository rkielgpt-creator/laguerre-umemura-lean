module
public import LaguerreNormalization
@[expose] public section
namespace LaguerreDiscriminant
open Matrix Finset
noncomputable section

/-- Turn a Pascal entry into a row factor, a column factor and a descending
factorial at the complement of the column index.  The formula includes zero
entries above the natural triangular boundary. -/
theorem choose_descFactorial (d a b : ℕ) (ha : a≤d) (hb : b≤d) :
    (a.choose b:ℂ)=
      (a.factorial:ℂ)*((d-b).descFactorial (d-a):ℂ) /
        ((b.factorial:ℂ)*((d-b).factorial:ℂ)) := by
  by_cases hba : b≤a
  · have hdf : d-a≤d-b := by omega
    have h := Nat.factorial_mul_descFactorial hdf
    rw [show d-b-(d-a)=a-b by omega] at h
    have h1 : ((a-b).factorial:ℂ)*((d-b).descFactorial (d-a):ℂ)=((d-b).factorial:ℂ) := by exact_mod_cast h
    have h2 := Nat.choose_mul_factorial_mul_factorial hba
    have h2' : (a.choose b:ℂ)*(b.factorial:ℂ)*((a-b).factorial:ℂ)=(a.factorial:ℂ) := by exact_mod_cast h2
    have hbf : (b.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero b
    have hdf' : ((d-b).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (d-b)
    rw [eq_div_iff (mul_ne_zero hbf hdf'),←h1,←h2']
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.descFactorial_of_lt (by omega : d-b < d-a)]
    simp

def pascalMinor (m n : ℕ) (q : Fin n→ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => ((m+i.val+1).choose (q j):ℂ)

/-- The consecutively indexed Pascal minor appearing in equation (3.9) is
nonzero for a strictly increasing n-set contained in the last row index.
This uses a falling-factorial Vandermonde determinant, so no external
lattice-path positivity assumption is required. -/
theorem pascalMinor_nonzero (m n : ℕ) (q : Fin n→ℕ) (hq : StrictMono q)
    (hmax : ∀ j, q j≤m+n) : (pascalMinor m n q).det≠0 := by
  let d := m+n
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    ((d-q j).descFactorial (d-(m+i.val+1)):ℂ)
  let L : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => ((m+i.val+1).factorial:ℂ)
  let R : Matrix (Fin n) (Fin n) ℂ := diagonal fun j =>
    ((q j).factorial*((d-q j).factorial):ℂ)⁻¹
  have he : pascalMinor m n q=L*A*R := by
    apply Matrix.ext
    intro i j
    simp only [pascalMinor,L,R,A,Matrix.of_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
    rw [choose_descFactorial d (m+i.val+1) (q j) (by dsimp [d];have := i.isLt;omega) (hmax j)]
    rw [div_eq_mul_inv]
  have hrev : A.submatrix Fin.revPerm id =
      Matrix.of fun i j : Fin n => ((d-q j).descFactorial i.val:ℂ) := by
    apply Matrix.ext
    intro i j
    simp only [A,Matrix.submatrix_apply,Matrix.of_apply,Fin.revPerm_apply,id_eq]
    rw [show d-(m+i.rev.val+1)=i.val by dsimp [d];have := i.isLt;omega]
  have hv : Function.Injective (fun j : Fin n => ((d-q j:ℕ):ℂ)) := by
    intro i j hh
    change ((d-q i:ℕ):ℂ)=((d-q j:ℕ):ℂ) at hh
    have hh' : d-q i=d-q j := by exact_mod_cast hh
    have hi := hmax i
    have hj := hmax j
    apply hq.injective
    omega
  have hA : A.det≠0 := by
    intro ha
    have hh := Matrix.det_permute Fin.revPerm A
    rw [hrev,falling_det_vandermonde,ha,mul_zero] at hh
    exact (Matrix.det_vandermonde_ne_zero_iff.mpr hv) hh
  have hL : L.det≠0 := by
    change (diagonal fun i : Fin n => ((m+i.val+1).factorial:ℂ)).det≠0
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast Nat.factorial_ne_zero (m+i.val+1)
  have hR : R.det≠0 := by
    change (diagonal fun j : Fin n => ((q j).factorial*((d-q j).factorial):ℂ)⁻¹).det≠0
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    apply inv_ne_zero
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (q j)) (by exact_mod_cast Nat.factorial_ne_zero (d-q j))
  rw [he,Matrix.det_mul,Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero hL hA) hR

end
end LaguerreDiscriminant
