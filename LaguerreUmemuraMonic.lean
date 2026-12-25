module
public import LaguerreUmemuraDegree
public import Mathlib.GroupTheory.Perm.Fin
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

theorem oddLeading_left (m n : ℕ) (κ : ℂ) (j : Fin m) :
    (oddColumns m n κ (Sum.inl j)).coeff (2*j.val+1) =
      (-1:ℂ)*(1/2:ℂ)^(2*j.val+1)/((2*j.val+1).factorial:ℂ) := by
  have hd := oddColumns_degree m n κ (Sum.inl j)
  simp only [oddDegrees,Sum.elim_inl] at hd
  nth_rw 1 [←hd]
  rw [Polynomial.coeff_natDegree]
  simp only [oddColumns,Sum.elim_inl]
  rw [Polynomial.leadingCoeff_comp (by simp : (Polynomial.C (1/2:ℂ)*X).natDegree ≠ 0),
    laguerre_natDegree,laguerre_leadingCoeff,Polynomial.leadingCoeff_C_mul_X]
  rw [pow_add,pow_mul]
  norm_num
  ring

theorem oddLeading_right (m n : ℕ) (κ : ℂ) (j : Fin n) :
    (oddColumns m n κ (Sum.inr j)).coeff (2*j.val+1) =
      (1/2:ℂ)^(2*j.val+1)/((2*j.val+1).factorial:ℂ) := by
  have hd := oddColumns_degree m n κ (Sum.inr j)
  simp only [oddDegrees,Sum.elim_inr] at hd
  nth_rw 1 [←hd]
  rw [Polynomial.coeff_natDegree]
  simp only [oddColumns,Sum.elim_inr]
  rw [Polynomial.leadingCoeff_comp (by simp : (Polynomial.C (-1/2:ℂ)*X).natDegree ≠ 0),
    laguerre_natDegree,laguerre_leadingCoeff,Polynomial.leadingCoeff_C_mul_X]
  rw [div_mul_eq_mul_div,←mul_pow]
  norm_num

theorem odd_vandermonde_factor (k : ℕ) :
    (Matrix.vandermonde (fun j : Fin k=>((2*j.val+1:ℕ):ℂ))).det =
      (2:ℂ)^(∑ j : Fin k,j.val)*(∏ j : Fin k,(j.val.factorial:ℂ)) := by
  let v : Fin k → ℂ := fun j=>(j.val+1:ℕ)
  have h : (Matrix.vandermonde (fun j : Fin k=>((2*j.val+1:ℕ):ℂ))) =
      Matrix.vandermonde (fun j=>2*v j-1) := by
    congr 1
    funext j
    dsimp [v]
    push_cast
    ring
  rw [h,Matrix.det_vandermonde_sub]
  have hM : Matrix.vandermonde (fun j=>2*v j) =
      Matrix.vandermonde v * diagonal (fun j : Fin k=>(2:ℂ)^j.val) := by
    apply Matrix.ext
    intro i j
    simp [Matrix.mul_diagonal,Matrix.vandermonde_apply,mul_pow,mul_comm]
  rw [hM,Matrix.det_mul,Matrix.det_diagonal,Finset.prod_pow_eq_pow_sum]
  have hv : (Matrix.vandermonde v).det = ∏ j : Fin k,(j.val.factorial:ℂ) := by
    simpa [v] using (consecutive_vandermonde (n:=k) 0)
  rw [hv,mul_comm]

theorem mixedOrder_mixed_perm (m n : ℕ) (hm : 0<m) :
    ((finSumFinEquiv : Fin m⊕Fin n≃Fin (m+n)).symm.trans (mixedOrder m n)) =
      finCycle (⟨n,by omega⟩ : Fin (m+n)) := by
  ext i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin m⊕Fin n≃Fin (m+n)).surjective i
  rcases j with j|j
  ·
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,mixedOrder_val,Sum.elim_inl,finCycle_apply]
    rw [Fin.val_add]
    simp only [finSumFinEquiv_apply_left,Fin.val_castAdd]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  ·
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,mixedOrder_val,Sum.elim_inr,finCycle_apply]
    rw [Fin.val_add]
    simp only [finSumFinEquiv_apply_right,Fin.val_natAdd]
    have h : (m+j.val+n) = (m+n)+j.val := by omega
    rw [h,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]

theorem mixedOrder_sign (m n : ℕ) :
    Equiv.Perm.sign ((finSumFinEquiv : Fin m⊕Fin n≃Fin (m+n)).symm.trans (mixedOrder m n)) =
      (-1:ℤˣ)^(m*n) := by
  by_cases hm : 0<m
  · rw [mixedOrder_mixed_perm m n hm]
    have he : finCycle (⟨n,by omega⟩ : Fin (m+n)) = (finRotate (m+n))^n := by
      apply Equiv.ext
      intro i
      change finCycle (⟨n,by omega⟩ : Fin (m+n)) i = _
      rw [Equiv.Perm.coe_pow]
      exact congrFun finCycle_eq_finRotate_iterate i
    rw [he,map_pow,sign_finRotate,←pow_mul]
    have hx : (m+n-1)*n=m*n+n*(n-1) := by
      cases n with
      | zero => simp
      | succ k =>
        simp only [Nat.add_succ, Nat.succ_sub_one]
        ring
    rw [hx,pow_add,Even.neg_one_pow (Nat.even_mul_pred_self n),mul_one]
  · have hm0 : m=0 := by omega
    subst m
    have he : ((finSumFinEquiv : Fin 0⊕Fin n≃Fin (0+n)).symm.trans (mixedOrder 0 n)) =
        Equiv.refl (Fin (0+n)) := by
      ext i
      obtain ⟨j,rfl⟩ := (finSumFinEquiv : Fin 0⊕Fin n≃Fin (0+n)).surjective i
      rcases j with j|j
      · exact j.elim0
      · simp only [Equiv.trans_apply,mixedOrder_val,Sum.elim_inr,Equiv.refl_apply,finSumFinEquiv_apply_right,finSumFinEquiv_symm_apply_natAdd,Fin.val_natAdd,zero_add]
    rw [he]
    simp

/-- Explicit coefficients of the unnormalized, ordered mixed determinant. -/
theorem mixedUntransformed_top (m n : ℕ) (κ : ℂ) :
    (1/2:ℂ)^(m*n) * (mixedUntransformed (oddColumns m n κ)).det.leadingCoeff =
      (mixedLeftLead (oddColumns m n κ) oddDegrees).det *
      (mixedRightLead (oddColumns m n κ) oddDegrees).det := by
  have h := (mixedTransformed_leading (oddColumns m n κ) oddDegrees
    (fun j=>(oddColumns_degree m n κ j).le)
    (mul_ne_zero (mixedLeftLead_odd_ne m n κ) (mixedRightLead_odd_ne m n κ))).2
  rw [mixedTransformed_eq_mul,Matrix.det_mul,←RingHom.map_det,hermiteCoefficientMatrix_det,
    Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C] at h
  exact h

theorem mixedLeftLead_formula (m n : ℕ) (κ : ℂ) :
    (mixedLeftLead (oddColumns m n κ) oddDegrees).det =
      (2:ℂ)^(∑ j : Fin m,j.val)*(∏ j : Fin m,(j.val.factorial:ℂ)) *
      ∏ j : Fin m,((-1/2:ℂ)^n*((-1:ℂ)*(1/2:ℂ)^(2*j.val+1)/((2*j.val+1).factorial:ℂ))) := by
  let col : Fin m → ℂ := fun j=>(-1/2:ℂ)^n*
    (oddColumns m n κ (Sum.inl j)).coeff (oddDegrees (m:=m) (n:=n) (Sum.inl j))
  let d : Fin m → ℕ := fun j=>2*j.val+1
  have hM : mixedLeftLead (oddColumns m n κ) oddDegrees =
      Matrix.of (fun i j : Fin m=>((d j).descFactorial i.val:ℂ)*col j) := by
    apply Matrix.ext
    intro i j
    simp [mixedLeftLead,col,d,oddDegrees]; ring
  rw [hM,scaled_falling_det]
  unfold d
  rw [odd_vandermonde_factor]
  simp [col,oddDegrees,oddLeading_left]

theorem mixedRightLead_formula (m n : ℕ) (κ : ℂ) :
    (mixedRightLead (oddColumns m n κ) oddDegrees).det =
      (2:ℂ)^(∑ j : Fin n,j.val)*(∏ j : Fin n,(j.val.factorial:ℂ)) *
      ∏ j : Fin n,((1/2:ℂ)^m*((1/2:ℂ)^(2*j.val+1)/((2*j.val+1).factorial:ℂ))) := by
  let col : Fin n → ℂ := fun j=>(1/2:ℂ)^m*
    (oddColumns m n κ (Sum.inr j)).coeff (oddDegrees (m:=m) (n:=n) (Sum.inr j))
  let d : Fin n → ℕ := fun j=>2*j.val+1
  have hM : mixedRightLead (oddColumns m n κ) oddDegrees =
      Matrix.of (fun i j : Fin n=>((d j).descFactorial i.val:ℂ)*col j) := by
    apply Matrix.ext
    intro i j
    simp [mixedRightLead,col,d,oddDegrees]; ring
  rw [hM,scaled_falling_det]
  unfold d
  rw [odd_vandermonde_factor]
  simp [col,oddDegrees,oddLeading_right]

def oddTriangle (k : ℕ) : ℕ := ∑ j : Fin k,(j.val+1)

def oddRatio (k : ℕ) : ℂ := ∏ j : Fin k, (j.val.factorial:ℂ)/((2*j.val+1).factorial:ℂ)

theorem oddRatio_ne_zero (k : ℕ) : oddRatio k ≠ 0 := by
  unfold oddRatio
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  exact div_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (by exact_mod_cast Nat.factorial_ne_zero _)

theorem oddRatio_inverse (k : ℕ) :
    (oddRatio k)⁻¹ = ∏ j ∈ Finset.Ico 1 k, ((2*j+1).factorial:ℂ)/(j.factorial:ℂ) := by
  unfold oddRatio
  rw [←Finset.prod_inv_distrib]
  simp only [inv_div]
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ=>((2*j+1).factorial:ℂ)/(j.factorial:ℂ)) k]
  cases k with
  | zero => simp
  | succ k =>
    rw [Finset.prod_range_eq_mul_Ico _ (Nat.succ_pos _)]
    norm_num

theorem two_inverse_pow_cancel (a b : ℕ) :
    (2:ℂ)^a*(1/2:ℂ)^(a+b)=(1/2:ℂ)^b := by
  rw [pow_add,←mul_assoc,←mul_pow]
  norm_num

theorem mixedLeftLead_clean (m n : ℕ) (κ : ℂ) :
    (mixedLeftLead (oddColumns m n κ) oddDegrees).det =
      (-1/2:ℂ)^(m*n)*(-1:ℂ)^m*(1/2:ℂ)^(oddTriangle m)*oddRatio m := by
  rw [mixedLeftLead_formula,←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib,
    ←Finset.prod_mul_distrib]
  have h : (∏ j : Fin m, ((2:ℂ)^j.val*(j.val.factorial:ℂ)) *
      ((-1/2:ℂ)^n*((-1:ℂ)*(1/2:ℂ)^(2*j.val+1)/((2*j.val+1).factorial:ℂ)))) =
      ∏ j : Fin m, ((-1/2:ℂ)^n*(-1:ℂ)) *
        (1/2:ℂ)^(j.val+1)*((j.val.factorial:ℂ)/((2*j.val+1).factorial:ℂ)) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [show 2*j.val+1=j.val+(j.val+1) by omega]
    -- rearrange to cancel the shared power without altering the factorial.
    have hc := two_inverse_pow_cancel j.val (j.val+1)
    rw [←hc]
    ring
  rw [h,Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,Finset.prod_pow_eq_pow_sum]
  unfold oddTriangle oddRatio
  rw [mul_pow,←pow_mul,Nat.mul_comm n m]

theorem mixedRightLead_clean (m n : ℕ) (κ : ℂ) :
    (mixedRightLead (oddColumns m n κ) oddDegrees).det =
      (1/2:ℂ)^(m*n)*(1/2:ℂ)^(oddTriangle n)*oddRatio n := by
  rw [mixedRightLead_formula,←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib,
    ←Finset.prod_mul_distrib]
  have h : (∏ j : Fin n, ((2:ℂ)^j.val*(j.val.factorial:ℂ)) *
      ((1/2:ℂ)^m*((1/2:ℂ)^(2*j.val+1)/((2*j.val+1).factorial:ℂ)))) =
      ∏ j : Fin n, (1/2:ℂ)^m *
        (1/2:ℂ)^(j.val+1)*((j.val.factorial:ℂ)/((2*j.val+1).factorial:ℂ)) := by
    apply Finset.prod_congr rfl
    intro j _
    rw [show 2*j.val+1=j.val+(j.val+1) by omega]
    have hc := two_inverse_pow_cancel j.val (j.val+1)
    rw [←hc]
    ring
  rw [h,Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,Finset.prod_pow_eq_pow_sum]
  unfold oddTriangle oddRatio
  rw [←pow_mul]

theorem oddTriangle_twice (k : ℕ) : 2*oddTriangle k = k*(k+1) := by
  have h := twice_fin_triangle k
  unfold oddTriangle
  exact_mod_cast h

theorem oddTriangle_total (m n : ℕ) :
    m*n + oddTriangle m + oddTriangle n = (m+n)*(m+n+1)/2 := by
  have hm := oddTriangle_twice m
  have hn := oddTriangle_twice n
  have he : 2*(m*n+oddTriangle m+oddTriangle n)=(m+n)*(m+n+1) := by
    calc
      _ = 2*(m*n)+2*oddTriangle m+2*oddTriangle n := by ring
      _ = _ := by rw [hm,hn]; ring
  omega

theorem umemura_raw_leading (m n : ℕ) (κ : ℂ) :
    ((umemuraMatrix m n κ).det).leadingCoeff =
      (-1:ℂ)^m*(1/2:ℂ)^((m+n)*(m+n+1)/2)*oddRatio m*oddRatio n := by
  have h := mixedUntransformed_top m n κ
  have hs : ((umemuraMatrix m n κ).submatrix (mixedOrder m n)
      (finSumFinEquiv : Fin m⊕Fin n≃Fin (m+n))).det =
      Equiv.Perm.sign ((finSumFinEquiv : Fin m⊕Fin n≃Fin (m+n)).symm.trans (mixedOrder m n)) *
      (umemuraMatrix m n κ).det := by
    simpa only [Matrix.reindex_apply,Equiv.symm_symm] using Matrix.det_reindex (R:=ℂ[X]) (mixedOrder m n).symm (finSumFinEquiv : Fin m⊕Fin n≃Fin (m+n)).symm (umemuraMatrix m n κ)
  rw [mixedOdd_eq_umemura,hs,mixedOrder_sign,mixedLeftLead_clean,mixedRightLead_clean] at h
  simp only [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_pow,Polynomial.leadingCoeff_neg,Polynomial.leadingCoeff_one,Int.cast_pow, Int.cast_neg, Int.cast_one, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at h
  -- The two block shifts have the same sign as the row permutation.
  have hs' : (-1/2:ℂ)^(m*n) = (-1:ℂ)^(m*n)*(1/2:ℂ)^(m*n) := by
    rw [←mul_pow]
    norm_num
  rw [hs'] at h
  have hcancel : (1/2:ℂ)^(m*n)*(-1:ℂ)^(m*n) ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  apply mul_left_cancel₀ hcancel
  rw [←oddTriangle_total,pow_add,pow_add]
  calc
    _ = (1/2:ℂ)^(m*n) * (((-1:ℂ)^(m*n)) * ((umemuraMatrix m n κ).det).leadingCoeff) := by ring
    _ = _ := h.trans (by ring)

theorem umemura_monic (m n : ℕ) (κ : ℂ) : (umemura m n κ).Monic := by
  unfold Polynomial.Monic umemura
  rw [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,umemura_raw_leading]
  unfold umemuraNormalization
  rw [←oddRatio_inverse,←oddRatio_inverse]
  have hs : (-1:ℂ)^m*(-1:ℂ)^m=1 := by
    rw [←pow_add,←two_mul]
    exact Even.neg_one_pow ⟨m,by ring⟩
  have hp : (2:ℂ)^((m+n)*(m+n+1)/2)*(1/2:ℂ)^((m+n)*(m+n+1)/2)=1 := by
    rw [←mul_pow]
    norm_num
  calc
    _ = ((-1:ℂ)^m*(-1:ℂ)^m) *
      ((2:ℂ)^((m+n)*(m+n+1)/2)*(1/2:ℂ)^((m+n)*(m+n+1)/2)) *
      ((oddRatio m)⁻¹*oddRatio m)*((oddRatio n)⁻¹*oddRatio n) := by ring
    _ = 1 := by rw [hs,hp,inv_mul_cancel₀ (oddRatio_ne_zero m),inv_mul_cancel₀ (oddRatio_ne_zero n)]; norm_num

end
end LaguerreDiscriminant
