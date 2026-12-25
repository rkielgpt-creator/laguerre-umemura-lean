module
public import LaguerreMasudaBridge
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

/-- The precise all-column finite-difference variant (B.6). -/
def masudaAugmentedForward (m n : ℕ) (a z : ℂ) :
    Matrix (Fin (m+n+1)) (Fin (m+n+1)) ℂ :=
  Matrix.of fun i j=>if i.val<m then
    (signedLaguerre ((2*i.val+1:ℕ)-(j.val:ℕ):ℤ) (a-(m+n-j.val:ℕ))).eval (-z/2)
  else (-1:ℂ)^(m+n-j.val)*
    (signedLaguerre ((n:ℤ)-m-2*(i.val-m:ℕ)+(m+n:ℕ)) (a-(m+n-j.val:ℕ))).eval (z/2)

theorem masudaAugmentedForward_matrix (m n : ℕ) (a z : ℂ) :
    masudaAugmentedForward m n a z =
      (masudaAugmented m n a z*forwardMixRaw (m+n+1))*diagonal forwardColSign := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_diagonal,Matrix.mul_apply]
  let r:=m+n-j.val
  have hr : m+n+1-j.val=r+1 := by dsimp [r]; have := j.isLt; omega
  change _ = (∑ x : Fin (m+n+1),masudaAugmented m n a z i x*
    (if j.val ≤ x.val then (-1:ℂ)^(r-(x.val-j.val))*(r.choose (x.val-j.val):ℂ) else 0))*
      forwardColSign j
  by_cases hi : i.val<m
  · simp only [masudaAugmentedForward,masudaAugmented,Matrix.of_apply,if_pos hi]
    have hsum := forwardSum j (fun l=>(signedLaguerre ((2*i.val+1:ℕ)-(l:ℕ):ℤ) a).eval (-z/2))
      (fun l=>(-1:ℂ)^(r-l)*(r.choose l:ℂ))
    rw [hsum,hr]
    simp only [Nat.cast_add]
    have he : (∑ l∈range (r+1),(-1:ℂ)^(r-l)*(r.choose l:ℂ)*
        (signedLaguerre (((2*i.val+1:ℕ)-(j.val:ℕ):ℤ)-(l:ℕ)) a).eval (-z/2)) =
        (-1:ℂ)^r*(signedLaguerre ((2*i.val+1:ℕ)-(j.val:ℕ):ℤ) (a-r)).eval (-z/2) :=
      signedLaguerre_binomial_down a (-z/2) ((2*i.val+1:ℕ)-(j.val:ℕ):ℤ) r
    -- Reassociate the signed integer degree before using the scalar lemma.
    simp only [←sub_sub] at *
    push_cast at he ⊢
    rw [he]
    unfold forwardColSign
    change _ = ((-1:ℂ)^r * _) * (-1:ℂ)^r
    rw [mul_right_comm,←mul_pow]
    norm_num
    rfl
  · simp only [masudaAugmentedForward,masudaAugmented,Matrix.of_apply,if_neg hi]
    have hsum := forwardSum j (fun l=>(signedLaguerre ((n:ℤ)-m-2*(i.val-m:ℕ)+l) a).eval (z/2))
      (fun l=>(-1:ℂ)^(r-l)*(r.choose l:ℂ))
    rw [hsum,hr]
    simp only [Nat.cast_add,←add_assoc]
    rw [signedLaguerre_binomial_up a (z/2) ((n:ℤ)-m-2*(i.val-m:ℕ)+j.val) r]
    unfold forwardColSign
    have he : ((j.val:ℤ)+(r:ℤ))=(m+n:ℕ) := by dsimp [r]; have := j.isLt; omega
    have hk : ((n:ℤ)-m-2*(i.val-m:ℕ)+j.val+(r:ℕ)) =
        (n:ℤ)-m-2*(i.val-m:ℕ)+m+n := by
      push_cast at he
      omega
    rw [hk,show m+n+1-1-j.val=r by rfl]
    exact mul_comm _ _

theorem masudaAugmentedForward_det (m n : ℕ) (a z : ℂ) :
    (masudaAugmentedForward m n a z).det=(masudaMatrix m n a z).det := by
  rw [masudaAugmentedForward_matrix,Matrix.mul_assoc,Matrix.det_mul,forwardMixRaw_times_sign_det,mul_one,masudaAugmented_det]

end
end LaguerreDiscriminant
