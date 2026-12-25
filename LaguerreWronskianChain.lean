module
public import LaguerreHermiteParity
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

def chainCoeff (g:ℂ[X]) : ℕ→ℕ→ℂ[X]
  | 0,k => if k=0 then 1 else 0
  | i+1,0 => (chainCoeff g i 0).derivative
  | i+1,k+1 => (chainCoeff g i (k+1)).derivative+g.derivative*chainCoeff g i k

theorem chainCoeff_support (g:ℂ[X]) {i k:ℕ} (h:i<k) : chainCoeff g i k=0 := by
  induction i generalizing k with
  | zero => simp [chainCoeff,Nat.ne_of_gt h]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [chainCoeff,ih (by omega : i<k+1),ih (by omega : i<k)]
      simp

theorem chainCoeff_diag (g:ℂ[X]) (i:ℕ) : chainCoeff g i i=g.derivative^i := by
  induction i with
  | zero => simp [chainCoeff]
  | succ i ih =>
    rw [chainCoeff,chainCoeff_support g (by omega : i < i+1),ih]
    simp [pow_succ,mul_comm]

theorem iterate_comp_expand (p g:ℂ[X]) (i:ℕ) :
    (Polynomial.derivative^[i]) (p.comp g) =
      ∑ k∈range (i+1), chainCoeff g i k*((Polynomial.derivative^[k]) p).comp g := by
  induction i with
  | zero => simp [chainCoeff]
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih,Polynomial.derivative_sum]
    simp only [Polynomial.derivative_mul,Polynomial.derivative_comp,←Function.iterate_succ_apply']
    rw [Finset.sum_add_distrib]
    have hA : (∑ k∈range (i+1), (chainCoeff g i k).derivative*((Polynomial.derivative^[k]) p).comp g)=
        ∑ k∈range (i+2), (chainCoeff g i k).derivative*((Polynomial.derivative^[k]) p).comp g := by
      rw [Finset.sum_range_succ (fun k=>(chainCoeff g i k).derivative*((Polynomial.derivative^[k]) p).comp g) (i+1),chainCoeff_support g (by omega : i < i+1)]
      simp
    rw [hA,Finset.sum_range_succ' (f:=fun k=>(chainCoeff g i k).derivative*((Polynomial.derivative^[k]) p).comp g)]
    rw [Finset.sum_range_succ' (f:=fun k=>chainCoeff g (i+1) k*((Polynomial.derivative^[k]) p).comp g)]
    simp only [chainCoeff,add_mul,Finset.sum_add_distrib]
    have hB : (∑ k∈range (i+1), chainCoeff g i k*(g.derivative*((Polynomial.derivative^[k.succ]) p).comp g)) =
        ∑ k∈range (i+1), g.derivative*chainCoeff g i k*((Polynomial.derivative^[k+1]) p).comp g := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [Nat.succ_eq_add_one]
      ring
    rw [hB]
    abel

theorem wronskian_comp {n:ℕ} (p:Fin n→ℂ[X]) (g:ℂ[X]) :
    (wronskianMatrix fun j=> (p j).comp g).det =
      g.derivative^(∑ i:Fin n,i.val)*((wronskianMatrix p).det.comp g) := by
  let L:Matrix (Fin n) (Fin n) ℂ[X] := Matrix.of fun i k=>chainCoeff g i.val k.val
  let R := (Polynomial.compRingHom g).mapMatrix (wronskianMatrix p)
  have hM : wronskianMatrix (fun j => (p j).comp g)=L*R := by
    apply Matrix.ext
    intro i j
    simp only [wronskianMatrix,Matrix.of_apply,Matrix.mul_apply,L,R,RingHom.mapMatrix_apply,
      Matrix.map_apply,Polynomial.coe_compRingHom_apply]
    rw [iterate_comp_expand]
    rw [Fin.sum_univ_eq_sum_range (fun k=>chainCoeff g i.val k*((Polynomial.derivative^[k]) (p j)).comp g) n]
    apply Finset.sum_subset (Finset.range_mono (by have := i.isLt; omega))
    intro k hk hkn
    rw [chainCoeff_support g (by simp at hkn;omega),zero_mul]
  have hL : L.det=g.derivative^(∑ i:Fin n,i.val) := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp only [L,Matrix.of_apply,chainCoeff_diag,Finset.prod_pow_eq_pow_sum]
    · intro i j hij
      exact chainCoeff_support _ hij
  have hR : R.det=(wronskianMatrix p).det.comp g := by
    unfold R
    rw [←RingHom.map_det]
    rfl
  rw [hM,Matrix.det_mul,hL,hR]

end
end LaguerreDiscriminant
