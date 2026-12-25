module
public import LaguerreMasudaB7
public import LaguerreMasudaMinor
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

def masudaLowerSign (m n : ℕ) (i : Fin (m+n)) : ℂ :=
  if i.val<m then 1 else -1

theorem masudaLowerSign_det (m n : ℕ) :
    (diagonal (masudaLowerSign m n)).det=(-1:ℂ)^n := by
  rw [Matrix.det_diagonal,Fin.prod_univ_add]
  simp [masudaLowerSign,Fin.val_castAdd,Fin.val_natAdd]

def lemmaD2 (m n : ℕ) (a z : ℂ) : Matrix (Fin (m+n+3)) (Fin (m+n+3)) ℂ :=
  (masudaB7Matrix (m+1) (n+1) (a+2) z).submatrix
    (finCongr (by omega : m+n+3=(m+1)+(n+1)+1))
    (finCongr (by omega : m+n+3=(m+1)+(n+1)+1))

theorem lemmaD2_det (m n : ℕ) (a z : ℂ) :
    (lemmaD2 m n a z).det=(masudaB7Matrix (m+1) (n+1) (a+2) z).det := by
  rw [lemmaD2,Matrix.det_submatrix_equiv_self]

theorem lemmaD2_top_first (m n : ℕ) (a z : ℂ) :
    ((lemmaD2 m n a z).submatrix (lemmaD_topRow m n).succAbove
       (0:Fin (m+n+3)).succAbove).det = (-1:ℂ)^(n+2)*(masudaMatrix m (n+2) a z).det := by
  have he : (lemmaD2 m n a z).submatrix (lemmaD_topRow m n).succAbove
      (0:Fin (m+n+3)).succAbove =
      diagonal (masudaLowerSign m (n+2))*masudaForward m (n+2) a z := by
    ext i j
    simp only [Matrix.diagonal_mul,Matrix.submatrix_apply,lemmaD2,masudaB7Matrix,masudaForward,
      masudaLowerSign,Matrix.of_apply,succAbove_val_general,
      lemmaD_topRow,Fin.val_mk,Fin.val_zero,not_lt_zero,ite_false,finCongr_apply,Fin.val_cast]
    split_ifs <;> simp_all
    all_goals try omega
    all_goals try (congr 2 <;> omega)
    all_goals try (congr 2 <;> push_cast <;> ring)
    all_goals try (congr 1 <;> congr 1 <;> push_cast <;> ring)
    all_goals try (rw [show 2+m+n-(1+j.val)=1+m+n-j.val by omega])
  rw [he,Matrix.det_mul,masudaLowerSign_det,masudaForward_det]

theorem lemmaD2_bottom_first (m n : ℕ) (a z : ℂ) :
    ((lemmaD2 m n a z).submatrix (lemmaD_bottomRow m n).succAbove
       (0:Fin (m+n+3)).succAbove).det = (-1:ℂ)^(n+1)*(masudaMatrix (m+1) (n+1) a z).det := by
  have he : (lemmaD2 m n a z).submatrix (lemmaD_bottomRow m n).succAbove
      (0:Fin (m+n+3)).succAbove =
      (diagonal (masudaLowerSign (m+1) (n+1))*masudaForward (m+1) (n+1) a z).submatrix
        (finCongr (by omega : m+n+2=(m+1)+(n+1)))
        (finCongr (by omega : m+n+2=(m+1)+(n+1))) := by
    ext i j
    simp only [Matrix.diagonal_mul,Matrix.submatrix_apply,lemmaD2,masudaB7Matrix,masudaForward,
      masudaLowerSign,Matrix.of_apply,succAbove_val_general,
      lemmaD_bottomRow,Fin.val_mk,Fin.val_zero,not_lt_zero,ite_false,finCongr_apply,Fin.val_cast]
    split_ifs <;> simp_all
    all_goals try omega
    all_goals have hj := j.isLt
    all_goals try (rw [show m+1+(n+1)-(j.val+1)=m+1+(n+1)-1-j.val by omega])
    all_goals try (congr 2 <;> omega)
    all_goals try (congr 2 <;> push_cast <;> ring)
    all_goals try (congr 1 <;> congr 1 <;> push_cast <;> ring)
    all_goals try (rw [show 2+m+n-(1+j.val)=1+m+n-j.val by omega])
    all_goals try (rw [show 2+m+n-1-j.val=1+m+n-j.val by omega])
  rw [he,Matrix.det_submatrix_equiv_self,Matrix.det_mul,masudaLowerSign_det,masudaForward_det]

theorem lemmaD2_center (m n : ℕ) (a z : ℂ) :
    ((lemmaD2 m n a z).submatrix
      ((lemmaD_topRow m n).succAbove ∘ (⟨m,by omega⟩ : Fin (m+n+2)).succAbove)
      ((0:Fin (m+n+3)).succAbove ∘ (Fin.last (m+n+1)).succAbove)).det =
        (masudaMatrix m (n+1) (a-1) z).det := by
  have he : (lemmaD2 m n a z).submatrix
      ((lemmaD_topRow m n).succAbove ∘ (⟨m,by omega⟩ : Fin (m+n+2)).succAbove)
      ((0:Fin (m+n+3)).succAbove ∘ (Fin.last (m+n+1)).succAbove) =
      masudaForward m (n+1) (a-1) z := by
    ext i j
    simp only [Matrix.submatrix_apply,Function.comp_apply,lemmaD2,masudaB7Matrix,masudaForward,
      Matrix.of_apply,Fin.succAbove_last,Fin.val_castSucc,succAbove_val_general,
      lemmaD_topRow,Fin.val_mk,Fin.val_zero,not_lt_zero,ite_false,finCongr_apply,Fin.val_cast]
    split_ifs <;> simp_all
    all_goals try omega
    all_goals have hj := j.isLt
    all_goals try (rw [show m+1+(n+1)-(j.val+1)=m+n-j.val+1 by omega]; push_cast)
    all_goals try (rw [show m+n-j.val+1+1=m+n-j.val+2 by omega, pow_add]; norm_num)
    all_goals try (congr 2 <;> omega)
    all_goals try (congr 2 <;> push_cast <;> ring)
    all_goals try (congr 1 <;> congr 1 <;> push_cast <;> ring)
    all_goals try (rw [show 2+m+n-(1+j.val)=m+n-j.val+1 by omega]; push_cast; ring)
  rw [he,masudaForward_det]

theorem lemmaD2_top_last (m n : ℕ) (a z : ℂ) :
    ((lemmaD2 m n a z).submatrix (lemmaD_topRow m n).succAbove
       (Fin.last (m+n+2)).succAbove).det =
      (-1:ℂ)^(n+2)*(masudaB7Matrix m (n+1) (a+1) z).det := by
  have he : (lemmaD2 m n a z).submatrix (lemmaD_topRow m n).succAbove
      (Fin.last (m+n+2)).succAbove =
      diagonal (masudaLowerSign m (n+2))*masudaB7Matrix m (n+1) (a+1) z := by
    ext i j
    simp only [Matrix.submatrix_apply,lemmaD2,masudaB7Matrix,
      masudaLowerSign,Matrix.diagonal_mul,Matrix.of_apply,
      Fin.succAbove_last,Fin.val_castSucc,succAbove_val_general,lemmaD_topRow,
      Fin.val_mk,finCongr_apply,Fin.val_cast,masudaAugmentedForward,masudaB7Weights]
    have hj:=j.isLt
    split_ifs <;> simp_all
    all_goals try omega
    all_goals try (rw [show m+1+(n+1)-j.val=m+n+1-j.val+1 by omega]; push_cast)
    all_goals try (rw [show m+1+(n+1)-j.val+1=m+n+1-j.val+1+1 by omega, pow_succ]; norm_num)
    all_goals try (push_cast; ring_nf)
    all_goals try (rw [show 2+m+n-j.val=1+m+n-j.val+1 by omega]; push_cast; ring_nf)
    all_goals try (rw [show 2+m+n-j.val+1=1+m+n-j.val+1+1 by omega,pow_succ]; ring_nf)
    all_goals try (rw [pow_succ]; ring_nf)
    all_goals try (congr 2 <;> omega)
    all_goals try (congr 2 <;> push_cast <;> ring)
    all_goals try (congr 1 <;> congr 1 <;> push_cast <;> ring)
  rw [he,Matrix.det_mul,masudaLowerSign_det]

theorem lemmaD2_bottom_last (m n : ℕ) (a z : ℂ) :
    ((lemmaD2 m n a z).submatrix (lemmaD_bottomRow m n).succAbove
       (Fin.last (m+n+2)).succAbove).det =
      (-1:ℂ)^(n+1)*(masudaB7Matrix (m+1) n (a+1) z).det := by
  have he : (lemmaD2 m n a z).submatrix (lemmaD_bottomRow m n).succAbove
      (Fin.last (m+n+2)).succAbove =
      (diagonal (masudaLowerSign (m+1) (n+1))*masudaB7Matrix (m+1) n (a+1) z).submatrix
        (finCongr (by omega : m+n+2=(m+1)+n+1))
        (finCongr (by omega : m+n+2=(m+1)+n+1)) := by
    ext i j
    simp only [Matrix.submatrix_apply,lemmaD2,masudaB7Matrix,
      masudaLowerSign,Matrix.diagonal_mul,Matrix.of_apply,
      Fin.succAbove_last,Fin.val_castSucc,succAbove_val_general,lemmaD_bottomRow,
      Fin.val_mk,finCongr_apply,Fin.val_cast,masudaAugmentedForward,masudaB7Weights]
    have hj:=j.isLt
    split_ifs <;> simp_all
    all_goals try omega
    all_goals try (rw [show m+1+(n+1)-j.val=m+n+1-j.val+1 by omega]; push_cast)
    all_goals try (rw [show m+1+(n+1)-j.val+1=m+n+1-j.val+1+1 by omega, pow_succ]; norm_num)
    all_goals try (push_cast; ring_nf)
    all_goals try (rw [show 2+m+n-j.val=1+m+n-j.val+1 by omega]; push_cast; ring_nf)
    all_goals try (rw [show 2+m+n-j.val+1=1+m+n-j.val+1+1 by omega,pow_succ]; ring_nf)
    all_goals try (rw [pow_succ]; ring_nf)
    all_goals try (congr 2 <;> omega)
    all_goals try (congr 2 <;> push_cast <;> ring)
    all_goals try (congr 1 <;> congr 1 <;> push_cast <;> ring)
  rw [he,Matrix.det_submatrix_equiv_self,Matrix.det_mul,masudaLowerSign_det]

def masudaWeightProduct (m n : ℕ) (a : ℂ) : ℂ := ∏ i,masudaB7Weights m n a i

theorem masudaWeightProduct_top (m n : ℕ) (a : ℂ) :
    masudaWeightProduct (m+1) (n+1) (a+2) =
      ((a+(m:ℂ)-(n:ℂ)+1))*masudaWeightProduct m (n+1) (a+1) := by
  let f : Fin (m+n+3) → ℂ := fun i =>
    masudaB7Weights (m+1) (n+1) (a+2) (finCongr (by omega) i)
  have hp : masudaWeightProduct (m+1) (n+1) (a+2)=∏ i,f i := by
    unfold masudaWeightProduct f
    exact (Fintype.prod_equiv (finCongr (by omega : m+n+3=(m+1)+(n+1)+1)) f (masudaB7Weights (m+1) (n+1) (a+2)) (fun _=>rfl)).symm
  rw [hp,Fin.prod_univ_succAbove f (lemmaD_topRow m n)]
  have h1 : f (lemmaD_topRow m n)=a+(m:ℂ)-(n:ℂ)+1 := by
    simp [f,lemmaD_topRow,masudaB7Weights]
    ring
  have h2 : (∏ i:Fin (m+n+2),f ((lemmaD_topRow m n).succAbove i))=
    masudaWeightProduct m (n+1) (a+1) := by
    unfold masudaWeightProduct
    apply Finset.prod_congr rfl
    intro i _
    simp only [f,masudaB7Weights,finCongr_apply,Fin.val_cast,succAbove_val_general,lemmaD_topRow,Fin.val_mk]
    split_ifs <;> simp_all
    all_goals try omega
    all_goals push_cast <;> ring
  rw [h1,h2]

theorem masudaWeightProduct_bottom (m n : ℕ) (a : ℂ) :
    masudaWeightProduct (m+1) (n+1) (a+2) =
      (2*(n:ℂ)+3)*masudaWeightProduct (m+1) n (a+1) := by
  let f : Fin (m+n+3) → ℂ := fun i =>
    masudaB7Weights (m+1) (n+1) (a+2) (finCongr (by omega) i)
  have hp : masudaWeightProduct (m+1) (n+1) (a+2)=∏ i,f i := by
    unfold masudaWeightProduct f
    exact (Fintype.prod_equiv (finCongr (by omega : m+n+3=(m+1)+(n+1)+1)) f (masudaB7Weights (m+1) (n+1) (a+2)) (fun _=>rfl)).symm
  rw [hp,Fin.prod_univ_succAbove f (lemmaD_bottomRow m n)]
  have h1 : f (lemmaD_bottomRow m n)=2*(n:ℂ)+3 := by
    simp [f,lemmaD_bottomRow,masudaB7Weights]
    ring
  have h2 : (∏ i:Fin (m+n+2),f ((lemmaD_bottomRow m n).succAbove i))=
    masudaWeightProduct (m+1) n (a+1) := by
    unfold masudaWeightProduct
    refine Fintype.prod_equiv (finCongr (by omega)) _ _ ?_
    intro i
    simp only [f,masudaB7Weights,finCongr_apply,Fin.val_cast,succAbove_val_general,lemmaD_bottomRow,Fin.val_mk]
    split_ifs <;> simp_all
    all_goals try omega
    all_goals push_cast <;> ring
  rw [h1,h2]

theorem masuda_bilinear_417_generic (m n : ℕ) (a z : ℂ) (hz : z≠0)
    (hW : ∀ i,masudaB7Weights (m+1) (n+1) (a+2) i≠0)
    (hT : ∀ i,masudaB7Weights m (n+1) (a+1) i≠0)
    (hB : ∀ i,masudaB7Weights (m+1) n (a+1) i≠0) :
    (z/2)*(masudaMatrix (m+1) (n+1) (a+2) z).det*
      (masudaMatrix m (n+1) (a-1) z).det =
      -(2*(n:ℂ)+3)*(masudaMatrix m (n+2) a z).det*
        (masudaMatrix (m+1) n (a+1) z).det+
      (a+(m:ℂ)-(n:ℂ)+1)*(masudaMatrix m (n+1) (a+1) z).det*
        (masudaMatrix (m+1) (n+1) a z).det := by
  let p:=lemmaD_topRow m n
  let q : Fin (m+n+2):=⟨m,by omega⟩
  let c : Fin (m+n+3):=0
  let d : Fin (m+n+2):=Fin.last (m+n+1)
  have hp : p.val≤q.val := by rfl
  have hc : c.val≤d.val := by simp [c,d]
  have hs : p.succAbove q=lemmaD_bottomRow m n := by
    apply Fin.ext
    simp [p,q,lemmaD_topRow,lemmaD_bottomRow,succAbove_val_general]
  have hd : c.succAbove d=Fin.last (m+n+2) := by
    apply Fin.ext
    simp [c,d,succAbove_val_general]
  have h := jacobiOrdered (lemmaD2 m n a z) p c q d hp hc
  rw [hs,hd] at h
  change (lemmaD2 m n a z).det * ((lemmaD2 m n a z).submatrix
      ((lemmaD_topRow m n).succAbove ∘ (⟨m,by omega⟩ : Fin (m+n+2)).succAbove)
      ((0:Fin (m+n+3)).succAbove ∘ (Fin.last (m+n+1)).succAbove)).det = 
      ((lemmaD2 m n a z).submatrix (lemmaD_topRow m n).succAbove (0:Fin (m+n+3)).succAbove).det *
      ((lemmaD2 m n a z).submatrix (lemmaD_bottomRow m n).succAbove (Fin.last (m+n+2)).succAbove).det -
      ((lemmaD2 m n a z).submatrix (lemmaD_topRow m n).succAbove (Fin.last (m+n+2)).succAbove).det *
      ((lemmaD2 m n a z).submatrix (lemmaD_bottomRow m n).succAbove (0:Fin (m+n+3)).succAbove).det at h
  rw [lemmaD2_det,lemmaD2_center,lemmaD2_top_first,lemmaD2_bottom_last,lemmaD2_top_last,lemmaD2_bottom_first] at h
  have hsign : (-1:ℂ)^(n+2)*(-1:ℂ)^(n+1)=-1 := by
    rw [←pow_add,show n+2+(n+1)=2*(n+1)+1 by omega,pow_succ,pow_mul]
    norm_num
  have hJ :
      (masudaB7Matrix (m+1) (n+1) (a+2) z).det*(masudaMatrix m (n+1) (a-1) z).det =
        -(masudaMatrix m (n+2) a z).det*(masudaB7Matrix (m+1) n (a+1) z).det+
        (masudaB7Matrix m (n+1) (a+1) z).det*(masudaMatrix (m+1) (n+1) a z).det := by
    rw [h]
    calc
      _ = ((-1:ℂ)^(n+2)*(-1:ℂ)^(n+1))*
          ((masudaMatrix m (n+2) a z).det*(masudaB7Matrix (m+1) n (a+1) z).det -
            (masudaB7Matrix m (n+1) (a+1) z).det*(masudaMatrix (m+1) (n+1) a z).det) := by ring
      _ = _ := by rw [hsign]; ring
  have hf := masudaB7_det (m+1) (n+1) (a+2) z hW
  have ht := masudaB7_det m (n+1) (a+1) z hT
  have hb := masudaB7_det (m+1) n (a+1) z hB
  change _ = masudaWeightProduct (m+1) (n+1) (a+2)*_ at hf
  change _ = masudaWeightProduct m (n+1) (a+1)*_ at ht
  change _ = masudaWeightProduct (m+1) n (a+1)*_ at hb
  have hf' : (masudaMatrix (m+1) (n+1) (a+2) z).det*(z/2)^(m+n+2) =
      masudaWeightProduct (m+1) (n+1) (a+2)*(masudaB7Matrix (m+1) (n+1) (a+2) z).det := by
    simpa only [show m+1+(n+1)=m+n+2 by omega] using hf
  have hb' : (masudaMatrix (m+1) n (a+1) z).det*(z/2)^(m+n+1) =
      masudaWeightProduct (m+1) n (a+1)*(masudaB7Matrix (m+1) n (a+1) z).det := by
    simpa only [show m+1+n=m+n+1 by omega] using hb
  have ht' : (masudaMatrix m (n+1) (a+1) z).det*(z/2)^(m+n+1) =
      masudaWeightProduct m (n+1) (a+1)*(masudaB7Matrix m (n+1) (a+1) z).det := by
    exact ht
  have hcalc :
      (masudaMatrix (m+1) (n+1) (a+2) z).det*(z/2)^(m+n+2)*
      (masudaMatrix m (n+1) (a-1) z).det =
      -(2*(n:ℂ)+3)*(masudaMatrix m (n+2) a z).det*
        (masudaMatrix (m+1) n (a+1) z).det*(z/2)^(m+n+1)+
      (a+(m:ℂ)-(n:ℂ)+1)*(masudaMatrix m (n+1) (a+1) z).det*
        (z/2)^(m+n+1)*(masudaMatrix (m+1) (n+1) a z).det := by
    rw [hf']
    calc
      _ = masudaWeightProduct (m+1) (n+1) (a+2)*
        ((masudaB7Matrix (m+1) (n+1) (a+2) z).det*(masudaMatrix m (n+1) (a-1) z).det) := by ring
      _ = -(2*(n:ℂ)+3)*(masudaMatrix m (n+2) a z).det*
          (masudaWeightProduct (m+1) n (a+1)*(masudaB7Matrix (m+1) n (a+1) z).det)+
          (a+(m:ℂ)-(n:ℂ)+1)*(masudaWeightProduct m (n+1) (a+1)*(masudaB7Matrix m (n+1) (a+1) z).det)*
            (masudaMatrix (m+1) (n+1) a z).det := by
        rw [hJ,mul_add]
        congr 1
        · rw [masudaWeightProduct_bottom]; ring
        · rw [masudaWeightProduct_top]; ring
      _ = _ := by rw [←hb',←ht']; ring
  have hx : (z/2)^(m+n+1)≠0 := pow_ne_zero _ (div_ne_zero hz (by norm_num))
  apply mul_right_cancel₀ hx
  rw [show m+n+2=m+n+1+1 by omega,pow_succ] at hcalc
  linear_combination hcalc

end
end LaguerreDiscriminant
