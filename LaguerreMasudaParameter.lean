module
public import LaguerreUmemuraJet
public import LaguerreSpecialization
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

def masudaSignedBi (k : ℤ) : BiPoly :=
  if 0≤k then deformedLaguerre k.toNat k.toNat 1 else 0

theorem masudaSignedBi_specialize (k : ℤ) (r : ℂ) :
    (masudaSignedBi k).map (Polynomial.evalRingHom r)=signedLaguerre k (r-1) := by
  by_cases hk : 0≤k
  · rw [masudaSignedBi,if_pos hk,signedLaguerre,if_pos hk,
      deformedLaguerre_specialize _ _ _ le_rfl]
    norm_num
  · simp [masudaSignedBi,signedLaguerre,hk]

/-- The actual determinant as a polynomial in its argument, with coefficients
in the polynomial ring in the generating parameter. -/
def masudaBi (m n : ℕ) : BiPoly :=
  (Matrix.of fun i j : Fin (m+n)=>if i.val<m then
    (masudaSignedBi ((2*i.val+1:ℕ)-(j.val:ℕ):ℤ)).comp
      (Polynomial.C (Polynomial.C (-1/2:ℂ))*X)
  else (masudaSignedBi ((n:ℤ)-m-2*(i.val-m:ℕ)+j.val)).comp
      (Polynomial.C (Polynomial.C (1/2:ℂ))*X)).det

theorem masudaBi_specialize (m n : ℕ) (r : ℂ) :
    (masudaBi m n).map (Polynomial.evalRingHom r)=Rm m n r := by
  apply Polynomial.funext
  intro z
  rw [masudaPolynomial_eval]
  let f : BiPoly→+* ℂ[X] := Polynomial.mapRingHom (Polynomial.evalRingHom r)
  change (f (masudaBi m n)).eval z=_
  unfold masudaBi
  rw [RingHom.map_det]
  let g := Polynomial.evalRingHom z
  change g _=_
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,masudaMatrix]
  by_cases hi : i.val<m <;> simp only [hi,if_true,if_false]
  all_goals
    dsimp [f,g]
    rw [Polynomial.map_comp,masudaSignedBi_specialize,Polynomial.map_mul,
      Polynomial.map_X,Polynomial.map_C,Polynomial.eval_comp,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X]
    norm_num [div_eq_mul_inv]
    congr 1
    ring

def masudaParameterJet (m n k : ℕ) (z : ℂ) : ℂ[X] :=
  ((Polynomial.derivative^[k]) (masudaBi m n)).eval (Polynomial.C z)

theorem masudaParameterJet_eval (m n k : ℕ) (z r : ℂ) :
    (masudaParameterJet m n k z).eval r =
      ((Polynomial.derivative^[k]) (Rm m n r)).eval z := by
  unfold masudaParameterJet
  let f := Polynomial.evalRingHom r
  change f _=_
  rw [←Polynomial.eval₂_hom f,Polynomial.eval₂_eq_eval_map,←Polynomial.iterate_derivative_map]
  simpa [f] using congrArg (fun p : ℂ[X] => ((Polynomial.derivative^[k]) p).eval z) (masudaBi_specialize m n r)

theorem jet_mul_top (p q : ℂ[X]) (z : ℂ) (k : ℕ)
    (h : ∀ j<k, ((Polynomial.derivative^[j]) p).eval z=0) :
    ((Polynomial.derivative^[k]) (p*q)).eval z =
      ((Polynomial.derivative^[k]) p).eval z*q.eval z := by
  rw [Polynomial.iterate_derivative_mul,Polynomial.eval_finsetSum,Finset.sum_eq_single 0]
  · simp
  · intro j hj hne
    have hjk : k-j<k := by have := Finset.mem_range.mp hj; omega
    simp [h _ hjk,Polynomial.eval_mul]
  · simp

theorem jet_iterate_add (p q : ℂ[X]) (k : ℕ) :
    (Polynomial.derivative^[k]) (p+q)=(Polynomial.derivative^[k]) p+(Polynomial.derivative^[k]) q := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply',ih,Polynomial.derivative_add]

/-- For each fixed argument the top-stack determinant is not identically
zero as a function of the generating parameter. This follows inductively
from the actual pure boundary differential Hirota relation, avoiding
asymptotic assumptions about its parameter degree. -/
theorem masudaParameterTop_ne (m : ℕ) (z : ℂ) :
    masudaParameterJet m 0 0 z≠0 := by
  induction m with
  | zero =>
    intro h
    have h0 := masudaParameterJet_eval 0 0 0 z 0
    rw [h,Polynomial.eval_zero,Function.iterate_zero, id_eq] at h0
    change (0:ℂ)=(masudaPolynomial 0 0 0).eval z at h0
    rw [masudaPolynomial_00,Polynomial.eval_one] at h0
    exact zero_ne_one h0
  | succ m ih =>
    intro h0
    have hAll : ∀ k : ℕ, masudaParameterJet (m+1) 0 k z=0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k hk =>
        cases k with
        | zero => exact h0
        | succ k =>
          have hp : masudaParameterJet (m+1) 0 (k+1) z*masudaParameterJet m 0 0 z=0 := by
            apply Polynomial.funext
            intro r
            simp only [Polynomial.eval_mul,masudaParameterJet_eval,Polynomial.eval_zero,
              Function.iterate_zero,id_eq]
            let F:=Rm (m+1) 0 r
            let G:=Rm m 0 r
            let Fm:=Rm (m+1) 0 (r-1)
            let Gp:=Rm m 0 (r+1)
            have hv : ∀ j≤k, ((Polynomial.derivative^[j]) F).eval z=0 := by
              intro j hj
              have h:=masudaParameterJet_eval (m+1) 0 j z r
              rw [hk j (by omega),Polynomial.eval_zero] at h
              exact h.symm
            have hvm : ∀ j≤k, ((Polynomial.derivative^[j]) Fm).eval z=0 := by
              intro j hj
              have h:=masudaParameterJet_eval (m+1) 0 j z (r-1)
              rw [hk j (by omega),Polynomial.eval_zero] at h
              exact h.symm
            have hvd : ∀ j<k, ((Polynomial.derivative^[j]) F.derivative).eval z=0 := by
              intro j hj
              rw [←Function.iterate_succ_apply]
              exact hv _ (by omega)
            have e1:=jet_mul_top F.derivative G z k hvd
            have e2:=jet_mul_top F G.derivative z k (fun j hj=>hv _ hj.le)
            have e3:=jet_mul_top F G z k (fun j hj=>hv _ hj.le)
            have e4:=jet_mul_top Fm Gp z k (fun j hj=>hvm _ hj.le)
            rw [←Function.iterate_succ_apply] at e1
            rw [hv k le_rfl,zero_mul] at e2 e3
            rw [hvm k le_rfl,zero_mul] at e4
            have h:=masudaBoundaryFirst m r
            change 2*(F.derivative*G-F*G.derivative)=F*G-Fm*Gp at h
            have he:=congrArg (fun p : ℂ[X]=>((Polynomial.derivative^[k]) p).eval z) h
            rw [show (2:ℂ[X])*(F.derivative*G-F*G.derivative)=
                (F.derivative*G-F*G.derivative)+(F.derivative*G-F*G.derivative) by ring,
              jet_iterate_add,Polynomial.iterate_derivative_sub,
              Polynomial.iterate_derivative_sub,Polynomial.eval_add,Polynomial.eval_sub,
              Polynomial.eval_sub,e1,e2,e3,e4] at he
            change ((Polynomial.derivative^[k+1]) F).eval z*G.eval z=0
            linear_combination he / 2
          exact (mul_eq_zero.mp hp).resolve_right ih
    let F:=Rm (m+1) 0 0
    have hf : F≠0 := masudaPolynomial_ne _ _ _
    have hh : ∀ j : ℕ, ((Polynomial.derivative^[j]) F).IsRoot z := by
      intro j
      have h:=masudaParameterJet_eval (m+1) 0 j z 0
      rw [hAll j,Polynomial.eval_zero] at h
      exact h.symm
    have bad := (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative (n:=F.rootMultiplicity z) hf).2
      (fun j _=>hh j)
    exact (Nat.lt_irrefl (F.rootMultiplicity z)) bad

end
end LaguerreDiscriminant
