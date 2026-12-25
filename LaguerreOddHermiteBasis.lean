module
public import LaguerreMixedMonomial
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

def oddHermitePrefix {n:ℕ} (p:Fin n→ℂ[X]) : (r:ℕ)→ℕ→Fin (n+r)→ℂ[X]
  | 0,_ => p
  | r+1,a => Fin.cons (probabilistsHermite (2*a+1)) (oddHermitePrefix p r (a+1))

theorem oddPrefix_left {n r a:ℕ} (p:Fin n→ℂ[X]) (i:Fin (n+r)) (hi:i.val < r) :
    oddPrefix p r a i=X^(2*(a+i.val)+1) := by
  induction r generalizing a with
  | zero => omega
  | succ r ih =>
    cases i using Fin.cases with
    | zero => simp [oddPrefix]
    | succ i =>
      rw [oddPrefix,Fin.cons_succ,ih (a:=a+1) i (by simpa using hi)]
      congr 1
      simp only [Fin.val_succ]
      omega

theorem oddPrefix_right {n r a:ℕ} (p:Fin n→ℂ[X]) (i:Fin (n+r)) (hi:r ≤ i.val) :
    oddPrefix p r a i=p ⟨i.val-r,by have:=i.isLt;omega⟩ := by
  induction r generalizing a with
  | zero => simp [oddPrefix]
  | succ r ih =>
    cases i using Fin.cases with
    | zero => simp at hi
    | succ i =>
      rw [oddPrefix,Fin.cons_succ,ih (a:=a+1) i (by simpa using hi)]
      congr 1
      apply Fin.ext
      simp

theorem oddHermitePrefix_left {n r a:ℕ} (p:Fin n→ℂ[X]) (i:Fin (n+r)) (hi:i.val < r) :
    oddHermitePrefix p r a i=probabilistsHermite (2*(a+i.val)+1) := by
  induction r generalizing a with
  | zero => omega
  | succ r ih =>
    cases i using Fin.cases with
    | zero => simp [oddHermitePrefix]
    | succ i =>
      rw [oddHermitePrefix,Fin.cons_succ,ih (a:=a+1) i (by simpa using hi)]
      congr 1
      simp only [Fin.val_succ]
      omega

theorem oddHermitePrefix_right {n r a:ℕ} (p:Fin n→ℂ[X]) (i:Fin (n+r)) (hi:r ≤ i.val) :
    oddHermitePrefix p r a i=p ⟨i.val-r,by have:=i.isLt;omega⟩ := by
  induction r generalizing a with
  | zero => simp [oddHermitePrefix]
  | succ r ih =>
    cases i using Fin.cases with
    | zero => simp at hi
    | succ i =>
      rw [oddHermitePrefix,Fin.cons_succ,ih (a:=a+1) i (by simpa using hi)]
      congr 1
      apply Fin.ext
      simp

def oddHermiteCoeff (j i:ℕ) : ℂ :=
    (2:ℂ)^j*((-1:ℂ)^j*(j.factorial:ℂ))*((-1:ℂ)^i/(i.factorial:ℂ))*
      genBinom (1/2+j) (j-i)*(1/2:ℂ)^i

theorem oddHermiteCoeff_diag (j:ℕ) : oddHermiteCoeff j j=1 := by
  unfold oddHermiteCoeff
  simp only [Nat.sub_self,genBinom_zero,mul_one]
  have hf:(j.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero j
  have h : ((2:ℂ)^j)*((1/2:ℂ)^j)=1 := by rw [←mul_pow];norm_num
  have h' : ((-1:ℂ)^j)*((-1:ℂ)^j)=1 := by rw [←mul_pow];norm_num
  calc
    _ = ((2:ℂ)^j*(1/2:ℂ)^j)*((-1:ℂ)^j*(-1:ℂ)^j)*((j.factorial:ℂ)/(j.factorial:ℂ)) := by ring
    _ = 1 := by rw [h,h',div_self hf];norm_num

theorem oddHermite_expand (j:ℕ) :
    probabilistsHermite (2*j+1)=∑ i∈range (j+1),Polynomial.C (oddHermiteCoeff j i)*X^(2*i+1) := by
  rw [(hermite_parity_laguerre j).2,monicLaguerre,Polynomial.mul_comp,Polynomial.C_comp,laguerre]
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_finsetSum,Polynomial.eval_monomial,Polynomial.eval_pow,
    halfSquare_eval,oddHermiteCoeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show x^(2*i+1)=x*(x^2)^i by rw [pow_add,pow_mul,pow_one];ring]
  rw [div_pow,one_div_pow]
  ring

theorem oddHermitePrefix_basis {n:ℕ} (p:Fin n→ℂ[X]) (r:ℕ) :
    (wronskianMatrix (oddHermitePrefix p r 0)).det=(wronskianMatrix (oddPrefix p r 0)).det := by
  classical
  let q:=oddPrefix p r 0
  let h:=oddHermitePrefix p r 0
  let U:Matrix (Fin (n+r)) (Fin (n+r)) ℂ[X] := Matrix.of fun i j=>
    if j.val<r then (if i.val≤j.val then Polynomial.C (oddHermiteCoeff j.val i.val) else 0)
    else if i=j then 1 else 0
  have hcol (j:Fin (n+r)) : h j=∑ i:Fin (n+r),q i*U i j := by
    by_cases hj:j.val<r
    · rw [show h j=probabilistsHermite (2*j.val+1) by
        unfold h;rw [oddHermitePrefix_left p j hj];simp]
      rw [oddHermite_expand]
      have hm (i:Fin (n+r)) : q i*U i j =
          if i.val≤j.val then Polynomial.C (oddHermiteCoeff j.val i.val)*X^(2*i.val+1) else 0 := by
        by_cases hi:i.val≤j.val
        · unfold U q
          rw [oddPrefix_left p i (by omega)]
          simp only [Matrix.of_apply,if_pos hj,if_pos hi,Nat.zero_add]
          ring
        · have hh : ¬i≤j := hi
          simp [U,hj,hi,hh]
      simp_rw [hm]
      rw [Fin.sum_univ_eq_sum_range (fun i=>if i≤j.val then Polynomial.C (oddHermiteCoeff j.val i)*X^(2*i+1) else 0)]
      trans ∑ i∈range (j.val+1),(if i≤j.val then Polynomial.C (oddHermiteCoeff j.val i)*X^(2*i+1) else 0)
      · apply Finset.sum_congr rfl
        intro i hi
        have hh:=Finset.mem_range.mp hi
        simp [show i≤j.val by omega]
      · apply Finset.sum_subset (Finset.range_mono (by omega))
        intro i hi hn
        have hh : ¬i≤j.val := by simp at hn;omega
        simp [hh]
    · have h1 : r≤j.val := by omega
      rw [show h j=q j by unfold h q;rw [oddHermitePrefix_right p j h1,oddPrefix_right p j h1]]
      simp only [U,Matrix.of_apply,if_neg hj]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb;simp [hb]
      · simp
  have hmat:wronskianMatrix h=wronskianMatrix q*U := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply,wronskianMatrix,Matrix.of_apply]
    rw [hcol,Polynomial.iterate_derivative_sum]
    apply Finset.sum_congr rfl
    intro b _
    unfold U
    simp only [Matrix.of_apply]
    split_ifs with hj hj' hj'
    · rw [mul_comm,Polynomial.iterate_derivative_C_mul,mul_comm (Polynomial.C _)]
    · simp
    · simp
    · simp
  have hdet:U.det=1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [U,oddHermiteCoeff_diag]
    · intro i j hij
      have hi:¬i.val≤j.val := by change j.val < i.val at hij;omega
      have he:i≠j := hij.ne'
      have hi' : ¬i≤j := hi
      simp [U,hi,hi',he]
  change (wronskianMatrix h).det=(wronskianMatrix q).det
  rw [hmat,Matrix.det_mul,hdet,mul_one]

end
end LaguerreDiscriminant
