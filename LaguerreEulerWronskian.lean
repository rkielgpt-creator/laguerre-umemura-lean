module
public import LaguerreEulerShift
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

def shiftEuler (d:ℕ) (p:ℂ[X]) := euler p-Polynomial.C (d:ℂ)*p

theorem shiftEuler_derivative_iter (d k:ℕ) (p:ℂ[X]) :
    (Polynomial.derivative^[k]) (shiftEuler d p) =
      X*((Polynomial.derivative^[k+1]) p)+Polynomial.C ((k:ℂ)-d)*((Polynomial.derivative^[k]) p) := by
  unfold shiftEuler euler
  rw [show X*p.derivative-Polynomial.C (d:ℂ)*p =
        X*p.derivative+(-Polynomial.C (d:ℂ)*p) by ring,
    iterate_derivative_add',iterate_derivative_X_mul,←Polynomial.C_neg,Polynomial.iterate_derivative_C_mul]
  simp only [Function.iterate_succ_apply]
  by_cases hk:k=0
  · subst k
    simp
  · have he:(k-1).succ=k := by omega
    have hder : (Polynomial.derivative^[k-1]) (Polynomial.derivative p)=(Polynomial.derivative^[k]) p := by
      rw [←Function.iterate_succ_apply,he]
    rw [hder,Polynomial.C_sub,sub_mul,Polynomial.C_neg]
    ring

theorem shiftEuler_own (d:ℕ) : shiftEuler d ((X:ℂ[X])^d)=0 := by
  simp [shiftEuler,euler_monomial_pow]

theorem shiftEuler_other (d e:ℕ) :
    shiftEuler d ((X:ℂ[X])^e)=Polynomial.C ((e:ℂ)-d)*X^e := by
  rw [shiftEuler,euler_monomial_pow,Polynomial.C_sub,sub_mul]

theorem shiftEuler_C_mul (d:ℕ) (a:ℂ) (p:ℂ[X]) :
    shiftEuler d (Polynomial.C a*p)=Polynomial.C a*shiftEuler d p := by
  rw [shiftEuler,euler_C_mul,shiftEuler]
  ring

/-- Single monomial-column elimination. Cross-multiplication keeps the
entire identity in the polynomial ring even at x=0. -/
theorem wronskian_prepend_monomial {n:ℕ} (d:ℕ) (p:Fin n→ℂ[X]) :
    X^n*(wronskianMatrix (Fin.cons (X^d) p)).det =
      X^d*(wronskianMatrix fun j=>shiftEuler d (p j)).det := by
  classical
  let q : Fin (n+1)→ℂ[X] := Fin.cons (X^d) p
  let W := wronskianMatrix q
  let L : Matrix (Fin (n+1)) (Fin (n+1)) ℂ[X] := Fin.cases
    (fun k=>if k=0 then 1 else 0)
    (fun i k=>(if k=i.succ then X else 0)+(if k=i.castSucc then Polynomial.C ((i.val:ℂ)-d) else 0))
  let M := L*W
  have hL0 (j:Fin (n+1)) : L 0 j=(if j=0 then 1 else 0) := rfl
  have hLS (i:Fin n) (j:Fin (n+1)) : L i.succ j=
      (if j=i.succ then X else 0)+(if j=i.castSucc then Polynomial.C ((i.val:ℂ)-d) else 0) := by
    simp [L]
  have hL : L.det=(X:ℂ[X])^n := by
    rw [Matrix.det_of_isLowerTriangular]
    · rw [Fin.prod_univ_succ]
      simp only [hL0,if_pos rfl,one_mul,hLS,Finset.prod_const]
      have hne (i:Fin n) : i.succ≠i.castSucc := by intro h;have hh:=congrArg Fin.val h;simp at hh
      simp [hne]
    · intro i j hij
      change i<j at hij
      cases i using Fin.cases with
      | zero =>
        have hj:j≠0 := by intro h; subst j; simp at hij
        simp [hL0,hj]
      | succ i =>
        have hi:i.succ < j := hij
        have hn1:j≠i.succ := hi.ne'
        have hn2:j≠i.castSucc := by intro h;subst j;change i.val+1 < i.val at hi;omega
        simp [hLS,hn1,hn2]
  have hM0 (j:Fin (n+1)) : M 0 j=q j := by
    unfold M
    rw [Matrix.mul_apply]
    simp only [hL0]
    rw [Finset.sum_eq_single 0]
    · simp [W,wronskianMatrix]
    · intro b _ hb; simp [hb]
    · simp
  have hMS (i:Fin n) (j:Fin (n+1)) :
      M i.succ j=(Polynomial.derivative^[i.val]) (shiftEuler d (q j)) := by
    unfold M
    rw [Matrix.mul_apply]
    simp only [hLS,add_mul,Finset.sum_add_distrib]
    have hA : (∑ k:Fin (n+1),(if k=i.succ then X else 0)*W k j)=X*W i.succ j := by simp
    have hB : (∑ k:Fin (n+1),(if k=i.castSucc then Polynomial.C ((i.val:ℂ)-d) else 0)*W k j)=
        Polynomial.C ((i.val:ℂ)-d)*W i.castSucc j := by simp
    rw [hA,hB,shiftEuler_derivative_iter]
    rfl
  have hzero (i:Fin n) : M i.succ 0=0 := by
    rw [hMS]
    change (Polynomial.derivative^[i.val]) (shiftEuler d ((X:ℂ[X])^d))=0
    rw [shiftEuler_own]
    simp
  have hsub : M.submatrix Fin.succ Fin.succ=wronskianMatrix (fun j=>shiftEuler d (p j)) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.submatrix_apply,hMS]
    change (Polynomial.derivative^[i.val]) (shiftEuler d (p j))=_
    rfl
  have hdet : M.det=X^d*(wronskianMatrix fun j=>shiftEuler d (p j)).det := by
    rw [Matrix.det_succ_column_zero,Fin.sum_univ_succ]
    simp only [hzero,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,Fin.val_zero,pow_zero,one_mul,
       hM0,Fin.cons_zero,Fin.succAbove_zero,hsub]
    rfl
  rw [←hdet,show M.det=L.det*W.det from Matrix.det_mul _ _,hL]

end
end LaguerreDiscriminant
