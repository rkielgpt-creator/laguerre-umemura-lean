module
public import LaguerreDiscriminantFormula
public import Mathlib.Algebra.Polynomial.FieldDivision
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000

theorem polynomialDiscriminant_eq_discr (f:ℂ[X]) (hd:0<f.natDegree) :
    polynomialDiscriminant f=f.discr := by
  have hf : f≠0 := by intro hz; simp [hz] at hd
  unfold polynomialDiscriminant derivativeResultant
  rw [Polynomial.resultant_deriv (Polynomial.natDegree_pos_iff_degree_pos.mp hd)]
  apply (div_eq_iff (Polynomial.leadingCoeff_ne_zero.mpr hf)).mpr
  rw [←mul_assoc,←mul_assoc,←mul_pow]
  norm_num
  ring

theorem common_root_not_coprime (f g:ℂ[X]) (z:ℂ) (hf:f.eval z=0) (hg:g.eval z=0) :
    ¬IsCoprime f g := by
  rintro ⟨a,b,h⟩
  have he := congrArg (fun p:ℂ[X]=>p.eval z) h
  simp [Polynomial.eval_mul,Polynomial.eval_add,hf,hg] at he

theorem laguerreResultant_exact_order {m n j:ℕ} (hn:0<n) (hj:0<j) (hj2:j≤m+n) :
    (laguerreResultantBi m n).rootMultiplicity (-(j:ℂ))=exceptionalOrder m n j := by
  let D := laguerreResultantBi m n
  let P := fun i:ℕ => (X-Polynomial.C (-((i+1:ℕ):ℂ)))^(exceptionalOrder m n (i+1))
  let Q := Polynomial.C D.leadingCoeff*∏ i∈(range (m+n)).erase (j-1), P i
  have hjmem : j-1∈range (m+n) := Finset.mem_range.mpr (by omega)
  have hP : exceptionalProduct m n = (∏ i∈(range (m+n)).erase (j-1),P i)*P (j-1) := by
    unfold exceptionalProduct P
    rw [Finset.prod_erase_mul _ _ hjmem]
  have hDne : D≠0 := laguerreResultantBi_ne_zero m n hn
  have hD : D=Q*(X-Polynomial.C (-(j:ℂ)))^(exceptionalOrder m n j) := by
    unfold Q
    conv_lhs => change laguerreResultantBi m n; rw [laguerre_discriminant_factorization m n hn,hP]
    unfold P
    rw [show j-1+1=j by omega]
    ring
  have hQ : Q.eval (-(j:ℂ))≠0 := by
    unfold Q
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod]
    apply mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hDne)
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    unfold P
    simp only [Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
    apply pow_ne_zero
    intro hz
    have he : ((i+1:ℕ):ℂ)=(j:ℂ) := by linear_combination hz
    have hh := Nat.cast_injective he
    exact (Finset.mem_erase.mp hi).1 (by omega)
  have hQne : Q≠0 := by intro hz; rw [hz,Polynomial.eval_zero] at hQ; exact hQ rfl
  have hQorder : Q.rootMultiplicity (-(j:ℂ))=0 :=
    Polynomial.rootMultiplicity_eq_zero_iff.mpr (fun hz=>(hQ hz).elim)
  change D.rootMultiplicity (-(j:ℂ))=_
  rw [hD,Polynomial.rootMultiplicity_mul_X_sub_C_pow hQne,hQorder,zero_add]

theorem laguerre_simple_away_exceptional {m n:ℕ} (hn:0<n) (μ z:ℂ)
    (he:∀ i∈range (m+n), μ+n+((i+1:ℕ):ℂ)≠0)
    (hz:(laguerreT m n μ).IsRoot z) : (laguerreT m n μ).rootMultiplicity z=1 := by
  let f:=laguerreT m n μ
  have hd : 0<f.natDegree := by unfold f;rw [laguerreT_degree]; exact Nat.mul_pos hn (by omega)
  have hf : f≠0 := by intro h; simp [h] at hd
  have hR : derivativeResultant f≠0 := by
    unfold f
    have hval := laguerreResultantBi_eval m n (μ+n)
    rw [add_sub_cancel_right] at hval
    rw [←hval,laguerre_discriminant_factorization m n hn,Polynomial.eval_mul,Polynomial.eval_C]
    apply mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr (laguerreResultantBi_ne_zero m n hn))
    unfold exceptionalProduct
    rw [Polynomial.eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    simp only [Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_neg_eq_add]
    exact pow_ne_zero _ (he i hi)
  have hpos := (Polynomial.rootMultiplicity_pos hf).mpr hz
  by_contra hnot
  change f.rootMultiplicity z≠1 at hnot
  have hlt : 1<f.rootMultiplicity z := by omega
  have hder := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hf).mp hlt
  have hzero : f.resultant f.derivative=0 :=
    Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl hf,common_root_not_coprime f f.derivative z hder.1 hder.2⟩
  unfold derivativeResultant at hR
  rw [←Polynomial.natDegree_derivative] at hR
  exact hR hzero

end
end LaguerreDiscriminant
