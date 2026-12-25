module
public import LaguerreWronskianChain
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem iterate_derivative_X_mul (p:ℂ[X]) (k:ℕ) :
    (Polynomial.derivative^[k]) (X*p)=X*((Polynomial.derivative^[k]) p)+
      Polynomial.C (k:ℂ)*((Polynomial.derivative^[k-1]) p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Polynomial.derivative_add,Polynomial.derivative_mul,
      Polynomial.derivative_X,one_mul,Polynomial.derivative_C_mul]
    simp only [←Function.iterate_succ_apply',Nat.add_sub_cancel, Nat.cast_succ]
    by_cases hk:k=0
    · subst k
      simp [add_comm]
    · have h : k-1+1=k := by omega
      simp only [Nat.succ_eq_add_one]
      rw [h,Polynomial.C_add,add_mul,Polynomial.C_1,one_mul]
      ring

theorem wronskian_X_mul {n:ℕ} (p:Fin n→ℂ[X]) :
    (wronskianMatrix fun j=>X*p j).det=X^n*(wronskianMatrix p).det := by
  classical
  let L:Matrix (Fin n) (Fin n) ℂ[X] := Matrix.of fun i k=>
    (if i=k then X else 0)+(if k.val+1=i.val then Polynomial.C (i.val:ℂ) else 0)
  have hM : wronskianMatrix (fun j=>X*p j)=L*wronskianMatrix p := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply,L,Matrix.of_apply,add_mul,Finset.sum_add_distrib]
    have hdiag : (∑ k:Fin n,(if i=k then X else 0)*wronskianMatrix p k j)=X*wronskianMatrix p i j := by simp
    rw [hdiag]
    change _ = X*((Polynomial.derivative^[i.val]) (p j))+_
    simp only [wronskianMatrix,Matrix.of_apply]
    rw [iterate_derivative_X_mul]
    congr 1
    by_cases hi:i.val=0
    · simp [hi]
    · let k:Fin n := ⟨i.val-1,by omega⟩
      have hk:k.val+1=i.val := by dsimp [k]; omega
      rw [Finset.sum_eq_single k]
      · simp [hk,k]
      · intro b _ hbk
        have hne : b.val+1≠i.val := by intro h;apply hbk;apply Fin.ext;dsimp [k];omega
        simp [hne]
      · simp
  have hL : L.det=X^n := by
    rw [Matrix.det_of_isLowerTriangular]
    · simp [L]
    · intro i j hij
      change i<j at hij
      have h : i≠j := hij.ne
      have h' : j.val+1≠i.val := by change i.val<j.val at hij; omega
      simp [L,h,h']
  rw [hM,Matrix.det_mul,hL]

theorem wronskian_C_mul {n:ℕ} (p:Fin n→ℂ[X]) (a:Fin n→ℂ) :
    (wronskianMatrix fun j=>Polynomial.C (a j)*p j).det=
      Polynomial.C (∏ j:Fin n,a j)*(wronskianMatrix p).det := by
  let R:Matrix (Fin n) (Fin n) ℂ[X]:=diagonal fun j=>Polynomial.C (a j)
  have hM : wronskianMatrix (fun j=>Polynomial.C (a j)*p j)=wronskianMatrix p*R := by
    apply Matrix.ext
    intro i j
    simp only [R,Matrix.mul_diagonal,wronskianMatrix,Matrix.of_apply,Polynomial.iterate_derivative_C_mul]
    exact mul_comm _ _
  rw [hM,Matrix.det_mul,show R.det=Polynomial.C (∏ j:Fin n,a j) by
    unfold R;rw [Matrix.det_diagonal,map_prod],mul_comm]

end
end LaguerreDiscriminant
