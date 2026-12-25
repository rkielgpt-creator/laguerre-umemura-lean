module
public import LaguerreMasudaB7
public import Mathlib.Topology.Instances.Matrix
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset Set
noncomputable section

theorem genBinom_continuous {X : Type*} [TopologicalSpace X] (a : X→ℂ)
    (ha : Continuous a) (r : ℕ) : Continuous (fun x=>genBinom (a x) r) := by
  unfold genBinom
  exact (continuous_finsetProd _ fun i _=>ha.sub continuous_const).div_const _

theorem signedLaguerre_eval_continuous {X : Type*} [TopologicalSpace X] (a z : X→ℂ)
    (ha : Continuous a) (hz : Continuous z) (k : ℤ) :
    Continuous (fun x=>(signedLaguerre k (a x)).eval (z x)) := by
  by_cases hk : 0≤k
  · lift k to ℕ using hk
    simp only [signedLaguerre_nat,laguerre,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
    apply continuous_finsetSum
    intro q _
    exact (continuous_const.mul (genBinom_continuous (fun x=>a x+k) (ha.add continuous_const) (k-q))).mul (hz.pow q)
  · have he : ∀ x, signedLaguerre k (a x)=0 := by intro x; exact signedLaguerre_neg _ (by omega)
    simp only [he,Polynomial.eval_zero]
    exact continuous_const

theorem masuda_det_continuous {X : Type*} [TopologicalSpace X] (a z : X→ℂ)
    (ha : Continuous a) (hz : Continuous z) (m n : ℕ) :
    Continuous (fun x=>(masudaMatrix m n (a x) (z x)).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  simp only [masudaMatrix,Matrix.of_apply]
  split_ifs
  · exact signedLaguerre_eval_continuous a (fun x=>-z x/2) ha (hz.neg.div_const _) _
  · exact signedLaguerre_eval_continuous a (fun x=>z x/2) ha (hz.div_const _) _

theorem masudaB7Weights_nonreal (m n : ℕ) (a : ℂ) (ha : a.im≠0) :
    ∀ i,masudaB7Weights m n a i≠0 := by
  intro i
  simp only [masudaB7Weights]
  split_ifs with h
  · intro he
    have hzero:=congrArg Complex.im he
    simpa using ha (by simpa using hzero)
  · have hi:=i.isLt
    have he : ((n:ℤ)-m-2*(i.val-m:ℕ)+(m+n:ℕ)+1:ℤ)>0 := by omega
    exact_mod_cast he.ne'

theorem dense_nonreal_complex : Dense {a : ℂ | a.im≠0} := by
  intro a
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases ha : a.im≠0
  · exact ⟨a,ha,by simpa⟩
  · let b := a+(ε/2:ℝ)*Complex.I
    have hpos : ε/2>0 := by linarith
    refine ⟨b,?_,?_⟩
    · simp [b,not_ne_iff.mp ha,ne_of_gt hpos]
    · rw [dist_eq_norm]
      have hb : a-b= -(↑(ε/2):ℂ)*Complex.I := by dsimp [b]; ring
      rw [hb,norm_mul,norm_neg,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,abs_of_pos hpos]
      linarith

end
end LaguerreDiscriminant
