module
public import LaguerreHermiteOrigin
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem laguerreLadder_degree (M n:ℕ) (a:ℂ) :
    (laguerreLadder M n a).natDegree=n*M := by
  let p : Fin n→ℂ[X] := fun j=>laguerre (M+j.val) a
  let D : Fin n→ℕ:=fun j=>M+j.val
  have hd : ∀ j, (p j).natDegree≤D j := fun j=>(laguerre_natDegree _ _).le
  have hc : ∀ j, (p j).coeff (D j)≠0 := by
    intro j
    rw [coeff_laguerre_top]
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero _)
  have hV : (Matrix.vandermonde fun j : Fin n => (D j:ℂ)).det≠0 := by
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j hij
    apply Fin.ext
    dsimp [D] at hij
    norm_cast at hij
    omega
  have hne : (Matrix.of fun i j : Fin n=>((D j).descFactorial i.val:ℂ)*(p j).coeff (D j)).det≠0 := by
    rw [scaled_falling_det]
    exact mul_ne_zero hV (Finset.prod_ne_zero_iff.mpr (fun j _=>hc j))
  have hdeg := (leading_wronskian_of_nonzero_matrix p D hd hne).1
  change ((laguerreLadder M n a).natDegree:ℤ)=_ at hdeg
  simp only [D,Nat.cast_add,Finset.sum_add_distrib,Finset.sum_const,Fintype.card_fin,Finset.card_univ,nsmul_eq_mul] at hdeg
  omega

theorem laguerreLadder_nonzero_simple (M n:ℕ) (hn:0<n) (a z:ℂ)
    (ha:∀ k:ℕ,a+(k:ℂ)+1≠0) (hz:z≠0) (hr:(laguerreLadder M n a).IsRoot z) :
    (laguerreLadder M n a).rootMultiplicity z=1 := by
  cases M with
  | zero =>
    have hd := laguerreLadder_degree 0 n a
    simp only [Nat.mul_zero] at hd
    have hc := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hne := laguerreLadder_origin_ne 0 n a ha
    rw [hc,Polynomial.eval_C] at hne
    exfalso
    apply hne
    rw [Polynomial.IsRoot,hc,Polynomial.eval_C] at hr
    exact hr
  | succ m =>
    have h : laguerreLadder (m+1) n a=laguerreT m n (a-n) := by
      rw [laguerreT_eq_rectangular,sub_add_cancel]
      unfold laguerreLadder rectangularWronskian wronskianMatrix
      congr 1
      apply Matrix.ext
      intro i j
      simp only [Matrix.of_apply]
      rw [show m+1+j.val=m+j.val+1 by omega]
    rw [h] at hr ⊢
    exact laguerre_nonzero_roots_simple m n hn _ z hz hr

theorem halfSquare_eval (z:ℂ) : halfSquare.eval z=z^2/2 := by
  simp [halfSquare]
  ring

theorem halfSquare_derivative : halfSquare.derivative=X := by
  unfold halfSquare
  rw [Polynomial.derivative_C_mul,Polynomial.derivative_X_pow]
  norm_num
  rw [←mul_assoc,←Polynomial.C_mul]
  norm_num

theorem composed_ladder_simple (p:ℂ[X]) (c:ℂ) (s:ℕ)
    (hc:c≠0) (hp:p.eval 0≠0)
    (hs:∀ z:ℂ,z≠0→p.IsRoot z→p.rootMultiplicity z=1) :
    (Polynomial.C c*X^s*p.comp halfSquare).rootMultiplicity 0=s ∧
    (∀ z:ℂ,z≠0→(Polynomial.C c*X^s*p.comp halfSquare).IsRoot z→
      (Polynomial.C c*X^s*p.comp halfSquare).rootMultiplicity z=1) := by
  let Q := Polynomial.C c*p.comp halfSquare
  let F := Polynomial.C c*X^s*p.comp halfSquare
  have hQ0 : Q.eval 0≠0 := by
    unfold Q
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,halfSquare_eval]
    simpa using mul_ne_zero hc hp
  have hQ : Q≠0 := by intro he; rw [he,Polynomial.eval_zero] at hQ0;exact hQ0 rfl
  have hF : F=Q*(X:ℂ[X])^s := by unfold F Q;ring
  have hFne : F≠0 := by rw [hF];exact mul_ne_zero hQ (pow_ne_zero _ Polynomial.X_ne_zero)
  have hr0 : Q.rootMultiplicity 0=0 := Polynomial.rootMultiplicity_eq_zero hQ0
  constructor
  · change F.rootMultiplicity 0=s
    rw [hF,←sub_zero (X:ℂ[X]),←Polynomial.C_0,Polynomial.rootMultiplicity_mul_X_sub_C_pow hQ,hr0,zero_add]
  · intro z hz hr
    change F.IsRoot z at hr
    change F.rootMultiplicity z=1
    have hroot : p.IsRoot (z^2/2) := by
      rw [Polynomial.IsRoot,hF,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X] at hr
      have hqr := (mul_eq_zero.mp hr).resolve_right (pow_ne_zero _ hz)
      unfold Q at hqr
      rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,halfSquare_eval] at hqr
      exact (mul_eq_zero.mp hqr).resolve_left hc
    have hzn : z^2/2≠0 := div_ne_zero (pow_ne_zero _ hz) (by norm_num)
    have hpn : p≠0 := by intro h;rw [h,Polynomial.eval_zero] at hp; exact hp rfl
    have hm := hs _ hzn hroot
    have hd : p.derivative.eval (z^2/2)≠0 := by
      intro h
      have h' := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hpn).mpr ⟨hroot,h⟩
      omega
    have hqd : Q.derivative.eval z≠0 := by
      unfold Q
      rw [Polynomial.derivative_C_mul,Polynomial.derivative_comp,halfSquare_derivative,Polynomial.eval_mul,
        Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_comp,halfSquare_eval]
      exact mul_ne_zero hc (mul_ne_zero hz hd)
    have hqroot : Q.eval z=0 := by
      unfold Q
      rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,halfSquare_eval]
      change p.eval (z^2/2)=0 at hroot
      rw [hroot,mul_zero]
    have hFd : F.derivative.eval z≠0 := by
      rw [hF,Polynomial.derivative_mul,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_mul,hqroot,zero_mul,add_zero,
        Polynomial.eval_pow,Polynomial.eval_X]
      exact mul_ne_zero hqd (pow_ne_zero _ hz)
    have hpos := (Polynomial.rootMultiplicity_pos hFne).mpr hr
    by_contra h
    have hlt : 1<F.rootMultiplicity z := by omega
    exact hFd ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hFne).mp hlt).2

def hermiteParityWronskian (M n e:ℕ) : ℂ[X] :=
    (wronskianMatrix fun j:Fin n=>probabilistsHermite (2*(M+j.val)+e)).det

def hermiteLadderFactor (M n:ℕ) : ℂ :=
    ∏ j:Fin n, (2:ℂ)^(M+j.val)*((-1:ℂ)^(M+j.val)*((M+j.val).factorial:ℂ))

theorem hermiteLadderFactor_ne (M n:ℕ) : hermiteLadderFactor M n≠0 := by
  unfold hermiteLadderFactor
  exact Finset.prod_ne_zero_iff.mpr (fun j _=>mul_ne_zero (pow_ne_zero _ (by norm_num))
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero _)))

theorem hermite_even_ladder_identity (M n:ℕ) :
    hermiteParityWronskian M n 0 =
      Polynomial.C (hermiteLadderFactor M n)*X^(∑ i:Fin n,i.val)*
        (laguerreLadder M n (-1/2)).comp halfSquare := by
  unfold hermiteParityWronskian
  have h : (fun j:Fin n=>probabilistsHermite (2*(M+j.val)+0)) =
      fun j:Fin n=>Polynomial.C ((2:ℂ)^(M+j.val)*((-1:ℂ)^(M+j.val)*((M+j.val).factorial:ℂ)))*
        (laguerre (M+j.val) (-1/2)).comp halfSquare := by
    funext j
    rw [Nat.add_zero,(hermite_parity_laguerre (M+j.val)).1,monicLaguerre,Polynomial.mul_comp,Polynomial.C_comp,
          ←mul_assoc,←Polynomial.C_mul]
  rw [h,wronskian_C_mul,wronskian_comp,halfSquare_derivative]
  unfold hermiteLadderFactor laguerreLadder
  ring

theorem hermite_odd_ladder_identity (M n:ℕ) :
    hermiteParityWronskian M n 1 =
      Polynomial.C (hermiteLadderFactor M n)*X^(n+(∑ i:Fin n,i.val))*
        (laguerreLadder M n (1/2)).comp halfSquare := by
  unfold hermiteParityWronskian
  have h : (fun j:Fin n=>probabilistsHermite (2*(M+j.val)+1)) =
      fun j:Fin n=>X*(Polynomial.C ((2:ℂ)^(M+j.val)*((-1:ℂ)^(M+j.val)*((M+j.val).factorial:ℂ)))*
        (laguerre (M+j.val) (1/2)).comp halfSquare) := by
    funext j
    rw [(hermite_parity_laguerre (M+j.val)).2,monicLaguerre,Polynomial.mul_comp,Polynomial.C_comp]
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    ring
  rw [h,wronskian_X_mul,wronskian_C_mul,wronskian_comp,halfSquare_derivative,pow_add]
  unfold hermiteLadderFactor laguerreLadder
  ring

theorem hermite_even_ladder_corollary (M n:ℕ) (hn:0<n) :
    (hermiteParityWronskian M n 0).rootMultiplicity 0=n*(n-1)/2 ∧
    (∀ z:ℂ,z≠0→(hermiteParityWronskian M n 0).IsRoot z→
      (hermiteParityWronskian M n 0).rootMultiplicity z=1) := by
  rw [hermite_even_ladder_identity,Fin.sum_univ_eq_sum_range (fun k=>k),Finset.sum_range_id]
  exact composed_ladder_simple _ _ _ (hermiteLadderFactor_ne M n)
    (laguerreLadder_origin_ne M n _ half_alpha_neg)
    (fun z hz hr=>laguerreLadder_nonzero_simple M n hn _ z half_alpha_neg hz hr)

theorem hermite_odd_ladder_corollary (M n:ℕ) (hn:0<n) :
    (hermiteParityWronskian M n 1).rootMultiplicity 0=n*(n+1)/2 ∧
    (∀ z:ℂ,z≠0→(hermiteParityWronskian M n 1).IsRoot z→
      (hermiteParityWronskian M n 1).rootMultiplicity z=1) := by
  rw [hermite_odd_ladder_identity,Fin.sum_univ_eq_sum_range (fun k=>k),Finset.sum_range_id]
  have h := composed_ladder_simple (laguerreLadder M n (1/2)) (hermiteLadderFactor M n) (n+n*(n-1)/2) (hermiteLadderFactor_ne M n)
    (laguerreLadder_origin_ne M n _ half_alpha_pos)
    (fun z hz hr=>laguerreLadder_nonzero_simple M n hn _ z half_alpha_pos hz hr)
  refine ⟨h.1.trans ?_,h.2⟩
  have h1 : n*(n+1)=n*(n-1)+2*n := by
    rw [show n+1=(n-1)+2 by omega,Nat.mul_add]
    omega
  omega

/-- Corollary 1.3 in its original arbitrary starting-index formulation. -/
theorem same_parity_Hermite_ladder (N r:ℕ) (hr:0<r) :
    let P := (wronskianMatrix fun j:Fin r=>probabilistsHermite (N+2*j.val)).det
    P.rootMultiplicity 0=(if N%2=0 then r*(r-1)/2 else r*(r+1)/2) ∧
    (∀ z:ℂ,z≠0→P.IsRoot z→P.rootMultiplicity z=1) := by
  let P := (wronskianMatrix fun j:Fin r=>probabilistsHermite (N+2*j.val)).det
  change P.rootMultiplicity 0=(if N%2=0 then r*(r-1)/2 else r*(r+1)/2) ∧
    (∀ z:ℂ,z≠0→P.IsRoot z→P.rootMultiplicity z=1)
  have hP : P=hermiteParityWronskian (N/2) r (N%2) := by
    unfold P hermiteParityWronskian
    have he : (fun j:Fin r=>probabilistsHermite (N+2*j.val))=
        (fun j:Fin r=>probabilistsHermite (2*(N/2+j.val)+N%2)) := by
      funext j
      have hj : N+2*j.val=2*(N/2+j.val)+N%2 := by omega
      rw [hj]
    rw [he]
  rw [hP]
  by_cases h:N%2=0
  · rw [if_pos h,h]
    exact hermite_even_ladder_corollary (N/2) r hr
  · rw [if_neg h,show N%2=1 by omega]
    exact hermite_odd_ladder_corollary (N/2) r hr

end
end LaguerreDiscriminant
