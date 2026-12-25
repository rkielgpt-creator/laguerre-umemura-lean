module
public import LaguerreWronskianMultiply
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

def alphaProd (a:ℂ) (d:ℕ) : ℂ := ∏ k∈range d,(a+(k:ℂ)+1)

theorem alphaProd_ne (a:ℂ) (ha:∀ k:ℕ,a+(k:ℂ)+1≠0) (d:ℕ) :
    alphaProd a d≠0 := Finset.prod_ne_zero_iff.mpr (fun k _=>ha k)

theorem genBinom_alphaProd (a:ℂ) {d i:ℕ} (hi:i≤d)
    (ha:∀ k:ℕ,a+(k:ℂ)+1≠0) :
    genBinom (a+d) (d-i)=alphaProd a d / (alphaProd a i*((d-i).factorial:ℂ)) := by
  unfold genBinom
  have hp : (∏ k∈range (d-i), (a+(d:ℂ)-(k:ℂ))) =
      ∏ k∈range (d-i),(a+((i+k:ℕ):ℂ)+1) := by
    rw [←Finset.prod_range_reflect (fun k:ℕ=>a+(d:ℂ)-(k:ℂ))]
    apply Finset.prod_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have h : d-i-1-k=d-(i+k+1) := by omega
    rw [h,Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hp]
  have hs := Finset.prod_range_add (fun k:ℕ=>a+(k:ℂ)+1) i (d-i)
  rw [show i+(d-i)=d by omega] at hs
  change alphaProd a d=alphaProd a i*∏ k∈range (d-i),(a+((i+k:ℕ):ℂ)+1) at hs
  rw [hs]
  have h1 := alphaProd_ne a ha i
  have h2 : ((d-i).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
  field_simp

theorem eval_derivative_laguerre_origin (a:ℂ) (ha:∀ k:ℕ,a+(k:ℂ)+1≠0) (d i:ℕ) :
    ((Polynomial.derivative^[i]) (laguerre d a)).eval 0 =
      ((-1:ℂ)^i/alphaProd a i)*((d.descFactorial i:ℂ)*(alphaProd a d/(d.factorial:ℂ))) := by
  rw [←Polynomial.coeff_zero_eq_eval_zero,Polynomial.coeff_iterate_derivative,zero_add,
      Nat.descFactorial_self,nsmul_eq_mul,coeff_laguerre]
  by_cases hi:i≤d
  · rw [if_pos hi,genBinom_alphaProd a hi ha]
    have hf : (i.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hD : (d.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hF : ((d-i).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hA := alphaProd_ne a ha i
    have h := Nat.factorial_mul_descFactorial hi
    have hc : ((d-i).factorial:ℂ)*(d.descFactorial i:ℂ)=(d.factorial:ℂ) := by exact_mod_cast h
    field_simp
    linear_combination alphaProd a d*hc.symm
  · rw [if_neg hi,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp

def laguerreLadder (M n:ℕ) (a:ℂ) : ℂ[X] :=
    (wronskianMatrix fun j:Fin n=>laguerre (M+j.val) a).det

theorem laguerreLadder_origin_ne (M n:ℕ) (a:ℂ) (ha:∀ k:ℕ,a+(k:ℂ)+1≠0) :
    (laguerreLadder M n a).eval 0≠0 := by
  let L:Matrix (Fin n) (Fin n) ℂ := diagonal fun i=>(-1:ℂ)^i.val/alphaProd a i.val
  let V:Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j=>((M+j.val).descFactorial i.val:ℂ)
  let R:Matrix (Fin n) (Fin n) ℂ := diagonal fun j=>alphaProd a (M+j.val)/((M+j.val).factorial:ℂ)
  have hM : (Polynomial.evalRingHom 0).mapMatrix (wronskianMatrix fun j:Fin n=>laguerre (M+j.val) a)=L*V*R := by
    apply Matrix.ext
    intro i j
    simp only [RingHom.mapMatrix_apply,Matrix.map_apply,wronskianMatrix,Matrix.of_apply,L,V,R,Matrix.diagonal_mul,Matrix.mul_diagonal]
    change ((Polynomial.derivative^[i.val]) (laguerre (M+j.val) a)).eval 0 = _
    rw [eval_derivative_laguerre_origin a ha]
    ring
  have hL : L.det≠0 := by
    unfold L
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _=>div_ne_zero (pow_ne_zero _ (by norm_num)) (alphaProd_ne a ha _))
  have hR : R.det≠0 := by
    unfold R
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun j _=>div_ne_zero (alphaProd_ne a ha _) (by exact_mod_cast Nat.factorial_ne_zero _))
  have hV : V.det≠0 := by
    unfold V
    rw [falling_det_vandermonde]
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j h
    apply Fin.ext
    exact_mod_cast (add_left_cancel ((Nat.cast_inj (R:=ℂ)).mp h))
  unfold laguerreLadder
  change (Polynomial.evalRingHom 0) _ ≠ 0
  rw [RingHom.map_det,hM,Matrix.det_mul,Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero hL hV) hR

theorem half_alpha_neg (k:ℕ) : (-1/2:ℂ)+(k:ℂ)+1≠0 := by
  intro h
  have hh := congrArg Complex.re h
  norm_num at hh
  have hkn : (0:ℝ)≤k := by positivity
  linarith

theorem half_alpha_pos (k:ℕ) : (1/2:ℂ)+(k:ℂ)+1≠0 := by
  intro h
  have hh := congrArg Complex.re h
  norm_num at hh
  have hkn : (0:ℝ)≤k := by positivity
  linarith

end
end LaguerreDiscriminant
