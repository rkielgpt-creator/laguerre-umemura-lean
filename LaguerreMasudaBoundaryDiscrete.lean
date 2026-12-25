module
public import LaguerreMasudaBoundary
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

def masudaTopOnly (m : ℕ) (a z : ℂ) : Matrix (Fin (m+1)) (Fin (m+1)) ℂ :=
  (masudaB7Matrix (m+1) 0 (a+1) z).submatrix Fin.castSucc Fin.castSucc

def masudaTopWeight (m : ℕ) (a : ℂ) (i : Fin (m+1)) : ℂ :=
  (2*i.val+1:ℕ)+a-m

theorem masudaTopWeight_eq (m : ℕ) (a : ℂ) (i : Fin (m+1)) :
    masudaB7Weights (m+1) 0 (a+1) i.castSucc=masudaTopWeight m a i := by
  have hi:=i.isLt
  simp [masudaB7Weights,masudaTopWeight,hi]
  ring

theorem masudaTopWeight_last (m : ℕ) (a : ℂ) :
    masudaB7Weights (m+1) 0 (a+1) (Fin.last (m+1))=1 := by
  simp [masudaB7Weights]

theorem masudaTopOnly_matrix (m : ℕ) (a z : ℂ) (hw : ∀ i,masudaTopWeight m a i≠0) :
    masudaForward (m+1) 0 a z*masudaB7Mix m a z =
      diagonal (masudaTopWeight m a)*masudaTopOnly m a z := by
  have hfull : ∀ i,masudaB7Weights (m+1) 0 (a+1) i≠0 := by
    intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · rw [masudaTopWeight_last]; norm_num
    · rw [masudaTopWeight_eq]; exact hw j
  have h := masudaB7_matrix (m+1) 0 (a+1) z hfull
  apply Matrix.ext
  intro i j
  have he := congrArg (fun M : Matrix (Fin (m+2)) (Fin (m+2)) ℂ=>M i.castSucc j.castSucc) h
  rw [Matrix.diagonal_mul] at he ⊢
  simp only [Matrix.mul_apply] at he ⊢
  rw [Fin.sum_univ_castSucc] at he
  have hzero : masudaB7Mix (m+1) (a+1) z (Fin.last (m+1)) j.castSucc=0 := by
    have hj:=j.isLt
    simp [masudaB7Mix,show (Fin.last (m+1):Fin (m+2))≠j.castSucc by intro h; have :=congrArg Fin.val h; simp at this; omega,
      show m+1+1≠j.val by omega]
  rw [hzero,mul_zero,add_zero,masudaTopWeight_eq] at he
  have hf (l : Fin (m+1)) :
      masudaAugmentedForward (m+1) 0 (a+1) z i.castSucc l.castSucc =
      masudaForward (m+1) 0 a z i l := by
    have hi:=i.isLt
    have hl:=l.isLt
    simp only [masudaAugmentedForward,masudaForward,Matrix.of_apply,Fin.val_castSucc,if_pos hi,add_zero]
    rw [show m+1-l.val=m-l.val+1 by omega]
    push_cast
    congr 2
    ring
  have hm (l : Fin (m+1)) :
      masudaB7Mix (m+1) (a+1) z l.castSucc j.castSucc=masudaB7Mix m a z l j := by
    simp [masudaB7Mix,Fin.castSucc_inj]
  simp_rw [hf,hm] at he
  exact he

theorem masudaTopOnly_det (m : ℕ) (a z : ℂ) (hw : ∀ i,masudaTopWeight m a i≠0) :
    (masudaMatrix (m+1) 0 a z).det*(z/2)^m =
      (∏ i,masudaTopWeight m a i)*(masudaTopOnly m a z).det := by
  have h:=congrArg Matrix.det (masudaTopOnly_matrix m a z hw)
  rw [Matrix.det_mul,Matrix.det_mul,masudaForward_det,masudaB7Mix_det,Matrix.det_diagonal] at h
  exact h


def boundaryD (m : ℕ) (a z : ℂ) : Matrix (Fin (m+2)) (Fin (m+2)) ℂ :=
  masudaB7Matrix (m+1) 0 (a+2) z

def boundaryTop (m : ℕ) : Fin (m+2) := ⟨m,by omega⟩

theorem boundaryD_bottom_last (m : ℕ) (a z : ℂ) :
    ((boundaryD m a z).submatrix (Fin.last (m+1)).succAbove
       (Fin.last (m+1)).succAbove).det=(masudaTopOnly m (a+1) z).det := by
  have h : (boundaryD m a z).submatrix (Fin.last (m+1)).succAbove
       (Fin.last (m+1)).succAbove=masudaTopOnly m (a+1) z := by
    rw [masudaTopOnly,boundaryD,show a+1+1=a+2 by ring]
    ext i j
    simp [Fin.succAbove_last]
  rw [h]

theorem boundaryD_top_first (m : ℕ) (a z : ℂ) :
    ((boundaryD m a z).submatrix (boundaryTop m).succAbove
       (0:Fin (m+2)).succAbove).det = -(masudaMatrix m 1 a z).det := by
  have he : (boundaryD m a z).submatrix (boundaryTop m).succAbove
      (0:Fin (m+2)).succAbove = diagonal (masudaLowerSign m 1)*masudaForward m 1 a z := by
    ext i j
    simp only [Matrix.diagonal_mul,Matrix.submatrix_apply,boundaryD,masudaB7Matrix,masudaForward,
      masudaLowerSign,Matrix.of_apply,succAbove_val_general,
      boundaryTop,Fin.val_mk,Fin.val_zero,not_lt_zero,ite_false]
    split_ifs <;> simp_all
    all_goals try omega
    all_goals try (congr 2 <;> omega)
    all_goals try (congr 2 <;> push_cast <;> ring)
    all_goals try (congr 1 <;> congr 1 <;> push_cast <;> ring)
    all_goals try (rw [show m+1-(1+j.val)=m-j.val by omega])
  rw [he,Matrix.det_mul,masudaLowerSign_det,masudaForward_det]
  ring

theorem boundaryD_bottom_first (m : ℕ) (a z : ℂ) :
    ((boundaryD m a z).submatrix (Fin.last (m+1)).succAbove
       (0:Fin (m+2)).succAbove).det = (masudaMatrix (m+1) 0 a z).det := by
  have he : (boundaryD m a z).submatrix (Fin.last (m+1)).succAbove
      (0:Fin (m+2)).succAbove=masudaForward (m+1) 0 a z := by
    ext i j
    have hi:=i.isLt
    have hj:=j.isLt
    simp only [Matrix.submatrix_apply,boundaryD,masudaB7Matrix,masudaForward,
      Matrix.of_apply,Fin.succAbove_last,Fin.val_castSucc,succAbove_val_general,
      Fin.val_zero,not_lt_zero,ite_false]
    split_ifs <;> simp_all
    all_goals try omega
    all_goals try (congr 2 <;> omega)
    all_goals try (congr 2 <;> push_cast <;> ring)
    all_goals try (congr 1 <;> congr 1 <;> push_cast <;> ring)
  rw [he,masudaForward_det]

theorem boundaryD_center (m : ℕ) (a z : ℂ) :
    ((boundaryD m a z).submatrix
      ((boundaryTop m).succAbove ∘ (Fin.last m).succAbove)
      ((0:Fin (m+2)).succAbove ∘ (Fin.last m).succAbove)).det =
        (masudaMatrix m 0 (a-1) z).det := by
  have he : (boundaryD m a z).submatrix
      ((boundaryTop m).succAbove ∘ (Fin.last m).succAbove)
      ((0:Fin (m+2)).succAbove ∘ (Fin.last m).succAbove) =
      masudaForward m 0 (a-1) z := by
    ext i j
    have hi:=i.isLt
    have hj:=j.isLt
    simp only [Matrix.submatrix_apply,Function.comp_apply,boundaryD,masudaB7Matrix,masudaForward,
      Matrix.of_apply,Fin.succAbove_last,Fin.val_castSucc,succAbove_val_general,
      boundaryTop,Fin.val_mk,Fin.val_zero,not_lt_zero,ite_false]
    split_ifs <;> simp_all
    all_goals try omega
    all_goals try (congr 2 <;> omega)
    all_goals try (congr 2 <;> push_cast <;> ring)
    all_goals try (congr 1 <;> congr 1 <;> push_cast <;> ring)
    have hj:=j.isLt
    rw [Nat.cast_sub (show j.val≤m-1 by omega),Nat.cast_sub (show 1≤m by omega)]
    push_cast
    ring
  rw [he,masudaForward_det]

theorem boundaryD_top_last (m : ℕ) (a z : ℂ) :
    ((boundaryD m a z).submatrix (boundaryTop m).succAbove
       (Fin.last (m+1)).succAbove).det =
      -(masudaB7Matrix m 0 (a+1) z).det := by
  have he : (boundaryD m a z).submatrix (boundaryTop m).succAbove
      (Fin.last (m+1)).succAbove =
      diagonal (masudaLowerSign m 1)*masudaB7Matrix m 0 (a+1) z := by
    ext i j
    have hj:=j.isLt
    simp only [Matrix.submatrix_apply,boundaryD,masudaB7Matrix,
      masudaLowerSign,Matrix.diagonal_mul,Matrix.of_apply,
      Fin.succAbove_last,Fin.val_castSucc,succAbove_val_general,boundaryTop,
      Fin.val_mk,masudaAugmentedForward,masudaB7Weights]
    split_ifs <;> simp_all
    all_goals try omega
    all_goals try (rw [show m+1-j.val=m-j.val+1 by omega]; push_cast)
    all_goals try (rw [show m+1-j.val+1=m-j.val+1+1 by omega,pow_succ]; norm_num)
    all_goals try (push_cast; ring_nf)
    all_goals try (congr 2 <;> omega)
    all_goals try (congr 2 <;> push_cast <;> ring)
    all_goals try (congr 1 <;> congr 1 <;> push_cast <;> ring)
  rw [he,Matrix.det_mul,masudaLowerSign_det]
  ring


theorem boundaryWeight_bottom (m : ℕ) (a : ℂ) :
    masudaWeightProduct (m+1) 0 (a+2)=∏ i,masudaTopWeight m (a+1) i := by
  unfold masudaWeightProduct
  rw [Fin.prod_univ_castSucc]
  simp_rw [show a+2=a+1+1 by ring,masudaTopWeight_eq,masudaTopWeight_last]
  ring

theorem boundaryWeight_top (m : ℕ) (a : ℂ) :
    masudaWeightProduct (m+1) 0 (a+2)=(a+m+2)*masudaWeightProduct m 0 (a+1) := by
  unfold masudaWeightProduct
  rw [Fin.prod_univ_succAbove _ (boundaryTop m)]
  have h1 : masudaB7Weights (m+1) 0 (a+2) (boundaryTop m)=a+m+2 := by
    simp [masudaB7Weights,boundaryTop]
    ring
  have h2 : (∏ i:Fin (m+1),masudaB7Weights (m+1) 0 (a+2) ((boundaryTop m).succAbove i))=
    ∏ i:Fin (m+1),masudaB7Weights m 0 (a+1) i := by
    apply Finset.prod_congr rfl
    intro i _
    simp only [masudaB7Weights,succAbove_val_general,boundaryTop,Fin.val_mk]
    split_ifs <;> simp_all
    all_goals try omega
    all_goals push_cast <;> ring
  rw [h1,h2]

theorem masuda_bilinear_417_pure_top_generic (m : ℕ) (a z : ℂ) (hz : z≠0)
    (hW : ∀ i,masudaB7Weights (m+1) 0 (a+2) i≠0)
    (hT : ∀ i,masudaB7Weights m 0 (a+1) i≠0)
    (hB : ∀ i,masudaTopWeight m (a+1) i≠0) :
    (z/2)*(masudaMatrix (m+1) 0 (a+2) z).det*
      (masudaMatrix m 0 (a-1) z).det =
      -(masudaMatrix m 1 a z).det*(masudaMatrix (m+1) 0 (a+1) z).det+
      (a+m+2)*(masudaMatrix m 0 (a+1) z).det*
        (masudaMatrix (m+1) 0 a z).det := by
  let p:=boundaryTop m
  let q : Fin (m+1):=Fin.last m
  let c : Fin (m+2):=0
  let d : Fin (m+1):=Fin.last m
  have hp : p.val≤q.val := by rfl
  have hc : c.val≤d.val := by simp [c,d]
  have hs : p.succAbove q=Fin.last (m+1) := by
    apply Fin.ext
    simp [p,q,boundaryTop,succAbove_val_general]
  have hd : c.succAbove d=Fin.last (m+1) := by
    apply Fin.ext
    simp [c,d,succAbove_val_general]
  have h := jacobiOrdered (boundaryD m a z) p c q d hp hc
  rw [hs,hd] at h
  change (boundaryD m a z).det * ((boundaryD m a z).submatrix
      ((boundaryTop m).succAbove ∘ (Fin.last m).succAbove)
      ((0:Fin (m+2)).succAbove ∘ (Fin.last m).succAbove)).det =
      ((boundaryD m a z).submatrix (boundaryTop m).succAbove (0:Fin (m+2)).succAbove).det *
      ((boundaryD m a z).submatrix (Fin.last (m+1)).succAbove (Fin.last (m+1)).succAbove).det -
      ((boundaryD m a z).submatrix (boundaryTop m).succAbove (Fin.last (m+1)).succAbove).det *
      ((boundaryD m a z).submatrix (Fin.last (m+1)).succAbove (0:Fin (m+2)).succAbove).det at h
  rw [boundaryD_center,boundaryD_top_first,boundaryD_bottom_last,boundaryD_top_last,boundaryD_bottom_first,boundaryD] at h
  have hf := masudaB7_det (m+1) 0 (a+2) z hW
  have ht := masudaB7_det m 0 (a+1) z hT
  have hb := masudaTopOnly_det m (a+1) z hB
  change _ = masudaWeightProduct (m+1) 0 (a+2)*_ at hf
  change _ = masudaWeightProduct m 0 (a+1)*_ at ht
  have hcalc :
      (masudaMatrix (m+1) 0 (a+2) z).det*(z/2)^(m+1)*
      (masudaMatrix m 0 (a-1) z).det =
      -(masudaMatrix m 1 a z).det*(masudaMatrix (m+1) 0 (a+1) z).det*(z/2)^m+
      (a+m+2)*(masudaMatrix m 0 (a+1) z).det*(z/2)^m*(masudaMatrix (m+1) 0 a z).det := by
    rw [hf]
    calc
      _ = masudaWeightProduct (m+1) 0 (a+2)*
        ((masudaB7Matrix (m+1) 0 (a+2) z).det*(masudaMatrix m 0 (a-1) z).det) := by ring
      _ = -(masudaMatrix m 1 a z).det*
          ((∏ i,masudaTopWeight m (a+1) i)*(masudaTopOnly m (a+1) z).det)+
          (a+m+2)*(masudaWeightProduct m 0 (a+1)*(masudaB7Matrix m 0 (a+1) z).det)*
            (masudaMatrix (m+1) 0 a z).det := by
        rw [h,mul_sub]
        rw [show -((masudaMatrix m 1 a z).det)*(masudaTopOnly m (a+1) z).det =
          -((masudaMatrix m 1 a z).det*(masudaTopOnly m (a+1) z).det) by ring]
        rw [show -(masudaB7Matrix m 0 (a+1) z).det*(masudaMatrix (m+1) 0 a z).det =
          -((masudaB7Matrix m 0 (a+1) z).det*(masudaMatrix (m+1) 0 a z).det) by ring]
        rw [mul_neg,mul_neg,sub_neg_eq_add]
        congr 1
        · rw [boundaryWeight_bottom]; ring
        · rw [boundaryWeight_top]; ring
      _ = _ := by rw [←hb,←ht]; ring
  have hx : (z/2)^m≠0 := pow_ne_zero _ (div_ne_zero hz (by norm_num))
  apply mul_right_cancel₀ hx
  rw [pow_succ] at hcalc
  linear_combination hcalc


def masuda417TopL (m : ℕ) (a z : ℂ) : ℂ :=
    (z/2)*(masudaMatrix (m+1) 0 (a+2) z).det*(masudaMatrix m 0 (a-1) z).det

def masuda417TopR (m : ℕ) (a z : ℂ) : ℂ :=
    -(masudaMatrix m 1 a z).det*(masudaMatrix (m+1) 0 (a+1) z).det+
      (a+m+2)*(masudaMatrix m 0 (a+1) z).det*(masudaMatrix (m+1) 0 a z).det

theorem masuda417TopL_continuous {X : Type*} [TopologicalSpace X] (a z : X→ℂ)
    (ha : Continuous a) (hz : Continuous z) (m : ℕ) :
    Continuous (fun x=>masuda417TopL m (a x) (z x)) := by
  unfold masuda417TopL
  exact ((hz.div_const 2).mul (masuda_det_continuous _ z (ha.add continuous_const) hz _ _)).mul
    (masuda_det_continuous _ z (ha.sub continuous_const) hz _ _)

theorem masuda417TopR_continuous {X : Type*} [TopologicalSpace X] (a z : X→ℂ)
    (ha : Continuous a) (hz : Continuous z) (m : ℕ) :
    Continuous (fun x=>masuda417TopR m (a x) (z x)) := by
  unfold masuda417TopR
  apply Continuous.add
  · exact ((masuda_det_continuous a z ha hz _ _).neg).mul
      (masuda_det_continuous _ z (ha.add continuous_const) hz _ _)
  · exact ((((ha.add continuous_const).add continuous_const)).mul
      (masuda_det_continuous _ z (ha.add continuous_const) hz _ _)).mul
      (masuda_det_continuous a z ha hz _ _)

theorem masuda417Top_nonreal (m : ℕ) (a z : ℂ) (ha : a.im≠0) :
    masuda417TopL m a z = masuda417TopR m a z := by
  have he : (fun z=>masuda417TopL m a z)=(fun z=>masuda417TopR m a z) := by
    apply Continuous.ext_on (dense_compl_singleton (0:ℂ))
      (masuda417TopL_continuous _ id continuous_const continuous_id m)
      (masuda417TopR_continuous _ id continuous_const continuous_id m)
    intro b hb
    have h0 : b≠0 := hb
    have hw := masudaB7Weights_nonreal (m+1) 0 (a+2) (by simpa using ha)
    have ht := masudaB7Weights_nonreal m 0 (a+1) (by simpa using ha)
    have hB (i : Fin (m+1)) : masudaTopWeight m (a+1) i≠0 := by
      rw [←masudaTopWeight_eq]
      simpa only [show a+1+1=a+2 by ring] using hw i.castSucc
    exact masuda_bilinear_417_pure_top_generic m a b h0 hw ht hB
  exact congrFun he z

/-- The second Masuda identity at arbitrary top-stack size and empty bottom
stack, with all exceptional parameters and zero argument included. -/
theorem masuda_bilinear_417_pure_top (m : ℕ) (a z : ℂ) :
    masuda417TopL m a z = masuda417TopR m a z := by
  have he : (fun a=>masuda417TopL m a z)=(fun a=>masuda417TopR m a z) := by
    apply Continuous.ext_on dense_nonreal_complex
      (masuda417TopL_continuous id _ continuous_id continuous_const m)
      (masuda417TopR_continuous id _ continuous_id continuous_const m)
    intro b hb
    exact masuda417Top_nonreal m b z hb
  exact congrFun he a


theorem masudaPolynomial_bilinear_417_pure_top (m : ℕ) (r : ℂ) :
    (Polynomial.C (1/2:ℂ)*Polynomial.X)*masudaPolynomial (m+1) 0 (r+2)*
      masudaPolynomial m 0 (r-1) =
      -masudaPolynomial m 1 r*masudaPolynomial (m+1) 0 (r+1)+
      Polynomial.C (r+(m:ℂ)+1)*masudaPolynomial m 0 (r+1)*
        masudaPolynomial (m+1) 0 r := by
  apply Polynomial.funext
  intro z
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_neg,masudaPolynomial_eval]
  have h:=masuda_bilinear_417_pure_top m (r-1) z
  unfold masuda417TopL masuda417TopR at h
  rw [show r-1+2=r+1 by ring,show r-1+1=r by ring,
    show r-1+(m:ℂ)+2=r+m+1 by ring] at h
  rw [show r+2-1=r+1 by ring,show r+1-1=r by ring]
  linear_combination h

end
end LaguerreDiscriminant
