module
public import LaguerreOddHermiteBasis
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

def prefixColumnWeight {n:ℕ} (c:Fin n→ℂ) : (r:ℕ)→Fin (n+r)→ℂ
  | 0 => c
  | r+1 => Fin.cons 1 (prefixColumnWeight c r)

theorem prefixColumnWeight_ne {n:ℕ} (c:Fin n→ℂ) (hc:∀ j,c j≠0) (r:ℕ) :
    ∀ i,prefixColumnWeight c r i≠0 := by
  induction r with
  | zero => exact hc
  | succ r ih =>
    intro i
    cases i using Fin.cases with
    | zero => simp [prefixColumnWeight]
    | succ i => exact ih i

theorem oddHermitePrefix_scale {n:ℕ} (p:Fin n→ℂ[X]) (c:Fin n→ℂ) (r a:ℕ) :
    oddHermitePrefix (fun j=>Polynomial.C (c j)*p j) r a=
      fun i=>Polynomial.C (prefixColumnWeight c r i)*oddHermitePrefix p r a i := by
  induction r generalizing a with
  | zero => rfl
  | succ r ih =>
    funext i
    cases i using Fin.cases with
    | zero => simp [oddHermitePrefix,prefixColumnWeight]
    | succ i =>
      simp only [oddHermitePrefix,prefixColumnWeight,Fin.cons_succ]
      exact congrFun (ih (a+1)) i

def mixedHermiteWronskian (M n k:ℕ) : ℂ[X] :=
    (wronskianMatrix (oddHermitePrefix (fun j:Fin n=>probabilistsHermite (2*(M+j.val))) (n+k) 0)).det

theorem mixedHermite_identity (M n k:ℕ) :
    ∃ c:ℂ,c≠0 ∧ mixedHermiteWronskian M n k=
      Polynomial.C c*X^(tri (k+1))*(laguerreLadder M n (-((n+k:ℕ):ℂ)-1/2)).comp halfSquare := by
  classical
  let r:=n+k
  let p:Fin n→ℂ[X]:=fun j=>(laguerre (M+j.val) (-1/2)).comp halfSquare
  let C:Fin n→ℂ:=fun j=>(2:ℂ)^(M+j.val)*((-1:ℂ)^(M+j.val)*((M+j.val).factorial:ℂ))
  have hC (j:Fin n):C j≠0 := mul_ne_zero (pow_ne_zero _ (by norm_num))
    (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero _))
  let B:=∏ i:Fin (n+r),prefixColumnWeight C r i
  have hB:B≠0 := Finset.prod_ne_zero_iff.mpr (fun i _=>prefixColumnWeight_ne C hC r i)
  have hp : (fun j:Fin n=>probabilistsHermite (2*(M+j.val)))=fun j=>Polynomial.C (C j)*p j := by
    funext j
    rw [(hermite_parity_laguerre (M+j.val)).1,monicLaguerre,Polynomial.mul_comp,Polynomial.C_comp,←mul_assoc,←Polynomial.C_mul]
  unfold mixedHermiteWronskian
  rw [hp,oddHermitePrefix_scale,wronskian_C_mul,oddHermitePrefix_basis]
  obtain ⟨c,hc,he⟩:=mixed_monomial_identity M n k
  change (wronskianMatrix (oddPrefix p r 0)).det=_ at he
  refine ⟨B*c,mul_ne_zero hB hc,?_⟩
  rw [he,Polynomial.C_mul]
  change Polynomial.C B*_=_
  ring

theorem negative_half_alpha (r j:ℕ) : (- (r:ℂ)-1/2)+(j:ℂ)+1≠0 := by
  intro h
  have hh:=congrArg Complex.re h
  norm_num at hh
  have hl : (2*(j:ℝ)-2*(r:ℝ)+1:ℝ)=0 := by linarith
  have hh' : (2*(j:ℤ)-2*(r:ℤ)+1:ℤ)=0 := by exact_mod_cast hl
  omega

/-- Canonical runner-zero rectangular beta-set Wronskians: all nonzero
roots simple and exact staircase order at the origin. -/
theorem rectangular_runner_zero_Hermite (M n k:ℕ) (hn:0<n) :
    (mixedHermiteWronskian M n k).rootMultiplicity 0=k*(k+1)/2 ∧
    (∀ z:ℂ,z≠0→(mixedHermiteWronskian M n k).IsRoot z→
      (mixedHermiteWronskian M n k).rootMultiplicity z=1) := by
  obtain ⟨c,hc,he⟩ := mixedHermite_identity M n k
  rw [he]
  have hh := composed_ladder_simple _ _ (tri (k+1)) hc
    (laguerreLadder_origin_ne M n _ (negative_half_alpha (n+k)))
    (fun z hz hr=>laguerreLadder_nonzero_simple M n hn _ z (negative_half_alpha (n+k)) hz hr)
  have ht:tri (k+1)=k*(k+1)/2 := by unfold tri;rw [Nat.add_sub_cancel,mul_comm]
  exact ⟨hh.1.trans ht,hh.2⟩

end
end LaguerreDiscriminant
