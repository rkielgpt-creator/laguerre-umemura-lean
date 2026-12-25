module
public import LaguerreActualGroups
@[expose] public section
namespace LaguerreDiscriminant
open Matrix Finset Polynomial
noncomputable section

def CPositive (z : ℂ) : Prop := ∃ x : ℝ, 0<x ∧ z=(x:ℂ)

theorem CPositive_nat {n : ℕ} (hn : 0<n) : CPositive (n:ℂ) := by
  exact ⟨n,by exact_mod_cast hn,by norm_cast⟩

theorem CPositive_one : CPositive 1 := ⟨1,by norm_num,by norm_num⟩

theorem CPositive.mul {a b : ℂ} (ha : CPositive a) (hb : CPositive b) : CPositive (a*b) := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  exact ⟨x*y,mul_pos hx hy,by push_cast; rfl⟩

theorem CPositive.inv {a : ℂ} (ha : CPositive a) : CPositive a⁻¹ := by
  obtain ⟨x,hx,rfl⟩ := ha
  exact ⟨x⁻¹,inv_pos.mpr hx,by push_cast; rfl⟩

theorem CPositive.ne_zero {a : ℂ} (ha : CPositive a) : a≠0 := by
  obtain ⟨x,hx,rfl⟩ := ha
  exact_mod_cast (ne_of_gt hx)

theorem CPositive.prod {ι : Type*} (s : Finset ι) (f : ι→ℂ)
    (hf : ∀ i∈s,CPositive (f i)) : CPositive (∏ i∈s,f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CPositive_one
  | @insert i s hi ih =>
    rw [prod_insert hi]
    exact (hf i (mem_insert_self _ _)).mul (ih (fun j hj => hf j (mem_insert_of_mem hj)))

theorem vandermonde_nat_pos {n : ℕ} (q : Fin n→ℕ) (hq : StrictMono q) :
    CPositive (Matrix.vandermonde fun i => (q i:ℂ)).det := by
  rw [Matrix.det_vandermonde]
  apply CPositive.prod
  intro i hi
  apply CPositive.prod
  intro j hj
  have h := hq (Finset.mem_Ioi.mp hj)
  exact ⟨(q j:ℝ)-q i,by exact sub_pos.mpr (by exact_mod_cast h),by push_cast; rfl⟩

theorem pascalMinor_det_formula (m n : ℕ) (q : Fin n→ℕ)
    (hmax : ∀ j, q j ≤ m+n) :
    (pascalMinor m n q).det =
      (∏ i : Fin n, ((m+i.val+1).factorial:ℂ)) *
      (Matrix.vandermonde fun j : Fin n => (q j:ℂ)).det *
      (∏ j : Fin n, ((q j).factorial*((m+n-q j).factorial):ℂ)⁻¹) := by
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
  have hcomp : (fun j : Fin n => ((d-q j:ℕ):ℂ)) = fun j => -(q j:ℂ)+d := by
    funext j
    rw [Nat.cast_sub (hmax j)]
    ring
  let V := Matrix.vandermonde fun j : Fin n => (q j:ℂ)
  have hneg : (Matrix.vandermonde fun j : Fin n => -(q j:ℂ))=
      V*diagonal (fun j : Fin n => (-1:ℂ)^j.val) := by
    apply Matrix.ext
    intro i j
    simp only [V,Matrix.vandermonde_apply,Matrix.mul_diagonal]
    rw [show -(q i:ℂ)=(-1:ℂ)*(q i:ℂ) by ring,mul_pow,mul_comm]
  have hdet := Matrix.det_permute Fin.revPerm A
  rw [hrev,falling_det_vandermonde,hcomp,Matrix.det_vandermonde_add,hneg,Matrix.det_mul,
    Matrix.det_diagonal,←reverse_sign] at hdet
  have hsign : (((Equiv.Perm.sign (@Fin.revPerm n):ℤ):ℂ))≠0 := by
    exact_mod_cast Units.ne_zero (Equiv.Perm.sign (@Fin.revPerm n))
  have hA : A.det=V.det := by
    apply mul_left_cancel₀ hsign
    rw [←hdet,mul_comm]
  rw [he,Matrix.det_mul,Matrix.det_mul,hA]
  simp [L,R,V,d,Matrix.det_diagonal]

theorem pascalMinor_det_pos (m n : ℕ) (q : Fin n→ℕ) (hq : StrictMono q)
    (hmax : ∀ j, q j ≤ m+n) : CPositive (pascalMinor m n q).det := by
  rw [pascalMinor_det_formula m n q hmax]
  apply CPositive.mul
  · apply CPositive.mul
    · apply CPositive.prod
      intro i hi
      exact CPositive_nat (Nat.factorial_pos _)
    · exact vandermonde_nat_pos q hq
  · apply CPositive.prod
    intro i hi
    apply CPositive.inv
    apply CPositive.mul
    · exact CPositive_nat (Nat.factorial_pos _)
    · exact CPositive_nat (Nat.factorial_pos _)

end
end LaguerreDiscriminant
