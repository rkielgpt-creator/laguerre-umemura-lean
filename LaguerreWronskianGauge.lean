module
public import LaguerreMasudaScale
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

def expWrShiftMatrix (k : ℕ) (d : ℂ) : Matrix (Fin k) (Fin k) ℂ[X] :=
  Matrix.of fun i j => Polynomial.C (((Polynomial.X+Polynomial.C d)^i.val).coeff j.val)

theorem expWrShiftMatrix_det (k : ℕ) (d : ℂ) : (expWrShiftMatrix k d).det=1 := by
  have ht : (expWrShiftMatrix k d).IsLowerTriangular := by
    intro i j hi
    simp only [expWrShiftMatrix,Matrix.of_apply]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
      rw [Polynomial.natDegree_pow_X_add_C]; exact hi)]
    simp
  rw [Matrix.det_of_isLowerTriangular _ ht]
  apply Finset.prod_eq_one
  intro i _
  simp only [expWrShiftMatrix,Matrix.of_apply]
  have hm : ((Polynomial.X+Polynomial.C d)^i.val).Monic := (Polynomial.monic_X_add_C d).pow _
  have he : ((Polynomial.X+Polynomial.C d)^i.val).coeff (((Polynomial.X+Polynomial.C d)^i.val).natDegree)=1 := hm.leadingCoeff
  simpa only [Polynomial.natDegree_pow_X_add_C,map_one] using congrArg Polynomial.C he

theorem expWr_shift_matrix {k : ℕ} (c : Fin k→ℂ) (p : Fin k→ℂ[X]) (d : ℂ) :
    expWrMatrix (fun j=>c j+d) p Fin.val =
      expWrShiftMatrix k d*expWrMatrix c p Fin.val := by
  apply Matrix.ext
  intro i j
  simp only [expWrMatrix,Matrix.of_apply,Matrix.mul_apply,expWrShiftMatrix]
  have h := operatorEval_apply_sum (c j) ((Polynomial.X+Polynomial.C d)^i.val) (p j) k
    (by rw [Polynomial.natDegree_pow_X_add_C]; exact i.isLt)
  rw [map_pow,operatorEval_X_add_C,expDerivativeEnd_pow_apply] at h
  rw [h]
  exact (Fin.sum_univ_eq_sum_range (fun l=>Polynomial.C (((Polynomial.X+Polynomial.C d)^i.val).coeff l)*((expDerivative (c j))^[l]) (p j)) k).symm

theorem expWr_shift {k : ℕ} (c : Fin k→ℂ) (p : Fin k→ℂ[X]) (d : ℂ) :
    expWr (fun j=>c j+d) p=expWr c p := by
  unfold expWr
  rw [expWr_shift_matrix,Matrix.det_mul,expWrShiftMatrix_det,one_mul]

theorem laguerre_scaled_left_shiftedDeriv (a : ℂ) (d : ℕ) :
    expDerivative 0 ((laguerre (d+1) a).comp (Polynomial.C (1/2:ℂ)*Polynomial.X)) =
      Polynomial.C (-1/2:ℂ)*(laguerre d (a+1)).comp (Polynomial.C (1/2:ℂ)*Polynomial.X) := by
  simp [expDerivative,Polynomial.derivative_comp,laguerre_derivative_succ]
  rw [show Polynomial.C (-1/2:ℂ)= -Polynomial.C (1/2:ℂ) by rw [←map_neg]; congr 1; ring]
  ring

theorem laguerre_scaled_right_shiftedDeriv (a : ℂ) (d : ℕ) :
    expDerivative (1/2) ((laguerre d a).comp (Polynomial.C (-1/2:ℂ)*Polynomial.X)) =
      Polynomial.C (1/2:ℂ)*(laguerre d (a+1)).comp (Polynomial.C (-1/2:ℂ)*Polynomial.X) := by
  cases d with
  | zero=>simp [expDerivative,laguerre,genBinom]
  | succ d =>
    unfold expDerivative
    rw [Polynomial.derivative_comp,laguerre_derivative_succ]
    have h := signedLaguerre_pascal ((d+1:ℕ):ℤ) a
    rw [signedLaguerre_nat,signedLaguerre_nat,show ((d+1:ℕ):ℤ)-1=(d:ℤ) by omega,signedLaguerre_nat] at h
    have hc := congrArg (fun p : ℂ[X]=>p.comp (Polynomial.C (-1/2:ℂ)*Polynomial.X)) h
    simp only [Polynomial.add_comp] at hc
    try simp only [Polynomial.neg_comp,Polynomial.derivative_mul,Polynomial.derivative_C,Polynomial.derivative_X,
      zero_mul,add_zero,mul_one]
    rw [show Polynomial.C (-1/2:ℂ)= -Polynomial.C (1/2:ℂ) by rw [←map_neg]; congr 1; ring] at hc ⊢
    linear_combination Polynomial.C (1/2:ℂ)*hc

theorem expDerivative_C_mul (c b : ℂ) (p : ℂ[X]) :
    expDerivative c (Polynomial.C b*p)=Polynomial.C b*expDerivative c p := by
  simp [expDerivative,Polynomial.derivative_C_mul]
  ring

theorem expDerivative_iterate_C_mul (c b : ℂ) (p : ℂ[X]) (k : ℕ) :
    (expDerivative c)^[k] (Polynomial.C b*p)=Polynomial.C b*((expDerivative c)^[k] p) := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [Function.iterate_succ_apply',ih,expDerivative_C_mul,Function.iterate_succ_apply']

theorem expDerivative_iterate_zero (c : ℂ) (k : ℕ) : (expDerivative c)^[k] 0=0 := by
  induction k with
  | zero=>rfl
  | succ k ih=>rw [Function.iterate_succ_apply',ih]; simp [expDerivative]

theorem laguerre_scaled_left_double (a : ℂ) (d : ℕ) :
    (expDerivative 0)^[2] ((laguerre (d+2) a).comp (Polynomial.C (1/2:ℂ)*Polynomial.X))=
      Polynomial.C (1/4:ℂ)*(laguerre d (a+2)).comp (Polynomial.C (1/2:ℂ)*Polynomial.X) := by
  rw [Function.iterate_succ_apply',Function.iterate_one,laguerre_scaled_left_shiftedDeriv,
    expDerivative_C_mul,laguerre_scaled_left_shiftedDeriv,←mul_assoc,←map_mul]
  congr 2 <;> ring

theorem laguerre_scaled_right_double (a : ℂ) (d : ℕ) :
    (expDerivative (1/2))^[2] ((laguerre d a).comp (Polynomial.C (-1/2:ℂ)*Polynomial.X))=
      Polynomial.C (1/4:ℂ)*(laguerre d (a+2)).comp (Polynomial.C (-1/2:ℂ)*Polynomial.X) := by
  rw [Function.iterate_succ_apply',Function.iterate_one,laguerre_scaled_right_shiftedDeriv,
    expDerivative_C_mul,laguerre_scaled_right_shiftedDeriv,←mul_assoc,←map_mul]
  congr 2 <;> ring

def umemuraAugRate (m n : ℕ) (j : Fin (m+n+2)) : ℂ :=
  if j.val<m+2 then -1/2 else 0

def umemuraAugColumn (m n : ℕ) (a : ℂ) (j : Fin (m+n+2)) : ℂ[X] :=
  if j.val=0 then 1
  else if j.val<m+2 then (laguerre (2*(j.val-1)+1) a).comp (Polynomial.C (1/2:ℂ)*Polynomial.X)
  else (laguerre (2*(j.val-(m+2))+1) a).comp (Polynomial.C (-1/2:ℂ)*Polynomial.X)

theorem laguerre_one_poly (a : ℂ) : laguerre 1 a=Polynomial.C (a+1)-Polynomial.X := by
  simp [laguerre,genBinom,Finset.sum_range_succ,Polynomial.monomial_one_one_eq_X]
  ring

theorem umemuraAug_double_entry (m n : ℕ) (a : ℂ) (j : Fin (m+n)) :
    (expDerivative (umemuraAugRate m n (finCongr (by omega) (Fin.natAdd 2 j))+1/2))^[2]
      (umemuraAugColumn m n a (finCongr (by omega) (Fin.natAdd 2 j))) =
      Polynomial.C (1/4:ℂ)*umemuraColumn m n (a+2) j := by
  simp only [umemuraAugRate,umemuraAugColumn,umemuraColumn,finCongr_apply,Fin.val_cast,Fin.val_natAdd]
  have h0 : 2+j.val≠0 := by omega
  have hlt : 2+j.val<m+2 ↔ j.val<m := by omega
  simp only [h0,if_false,hlt]
  by_cases hj : j.val<m
  · simp only [hj,if_true]
    have he : 2*(2+j.val-1)+1=2*j.val+1+2 := by omega
    rw [he,show (-1/2:ℂ)+1/2=0 by ring,laguerre_scaled_left_double]
  · simp only [hj,if_false,zero_add]
    rw [show 2+j.val-(m+2)=j.val-m by omega,laguerre_scaled_right_double]

theorem umemuraAug_doubleWr (m n : ℕ) (a : ℂ) :
    expWr (umemuraAugRate m n) (umemuraAugColumn m n a) =
      Polynomial.C (-1/2:ℂ)*(Polynomial.C (1/4:ℂ))^(m+n)*(umemuraMatrix m n (a+2)).det := by
  let e : Fin 2⊕Fin (m+n)≃Fin (m+n+2) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let c := fun j=>umemuraAugRate m n j+1/2
  let p := umemuraAugColumn m n a
  let A : Matrix (Fin 2) (Fin 2) ℂ[X] := !![1,Polynomial.C (a+1)-Polynomial.C (1/2:ℂ)*Polynomial.X;0,Polynomial.C (-1/2:ℂ)]
  let B : Matrix (Fin 2) (Fin (m+n)) ℂ[X] := Matrix.of fun i j=>
    (expWrMatrix c p Fin.val) (e (Sum.inl i)) (e (Sum.inr j))
  let D : Matrix (Fin (m+n)) (Fin (m+n)) ℂ[X] :=
    Polynomial.C (1/4:ℂ) • expWrMatrix (fun j=>umemuraRate m n j+1/2) (umemuraColumn m n (a+2)) Fin.val

  have heL (i : Fin 2) : (e (Sum.inl i)).val=i.val := by simp [e,Equiv.trans_apply]
  have heR (i : Fin (m+n)) : (e (Sum.inr i)).val=2+i.val := by simp [e,Equiv.trans_apply,Nat.add_comm]
  have hcL (i : Fin 2) : c (e (Sum.inl i))=0 := by
    have hi:=i.isLt
    simp only [c,umemuraAugRate,heL,if_pos (by omega : i.val<m+2)]
    ring
  have hp0 : p (e (Sum.inl (0:Fin 2)))=1 := by simp only [p,umemuraAugColumn,heL,Fin.val_zero]; simp
  have hp1 : p (e (Sum.inl (1:Fin 2)))=Polynomial.C (a+1)-Polynomial.C (1/2:ℂ)*Polynomial.X := by
    simp only [p,umemuraAugColumn,heL,Fin.val_one,one_ne_zero,if_false,show (1:ℕ)<m+2 by omega,if_pos]
    norm_num
    rw [laguerre_one_poly,Polynomial.sub_comp,Polynomial.C_comp,Polynomial.X_comp]
    simp [map_add]
  have hcR (j : Fin (m+n)) : c (e (Sum.inr j))=umemuraRate m n j+1/2 := by
    simp only [c,umemuraAugRate,umemuraRate,heR,show 2+j.val<m+2 ↔ j.val<m by omega]
  have he : (expWrMatrix c p Fin.val).submatrix e e=Matrix.fromBlocks A B 0 D := by
    apply Matrix.ext
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · simp only [Matrix.submatrix_apply,expWrMatrix,Matrix.of_apply,heL,hcL,Matrix.fromBlocks_apply₁₁]
      fin_cases i <;> fin_cases j <;>
        simp [hp0,hp1,A,expDerivative,Function.iterate_one]
      all_goals rw [←map_neg] <;> congr 1 <;> ring
    · rfl
    · simp only [Matrix.submatrix_apply,expWrMatrix,Matrix.of_apply,heR,hcL,Matrix.fromBlocks_apply₂₁,Matrix.zero_apply]
      rw [show 2+i.val=i.val+2 by omega,Function.iterate_add_apply]
      fin_cases j
      · change (expDerivative 0)^[i.val] ((expDerivative 0)^[2] (p (e (Sum.inl (0:Fin 2)))))=0
        rw [hp0]
        have hz : (expDerivative 0)^[2] (1:ℂ[X])=0 := by simp [Function.iterate_succ_apply',expDerivative]
        rw [hz,expDerivative_iterate_zero]
      · change (expDerivative 0)^[i.val] ((expDerivative 0)^[2] (p (e (Sum.inl (1:Fin 2)))))=0
        rw [hp1]
        have hz : (expDerivative 0)^[2] (Polynomial.C (a+1)-Polynomial.C (1/2:ℂ)*Polynomial.X)=0 := by
          simp [Function.iterate_succ_apply',expDerivative]
        rw [hz,expDerivative_iterate_zero]
    · simp only [Matrix.submatrix_apply,expWrMatrix,Matrix.of_apply,heR,Matrix.fromBlocks_apply₂₂,D,Matrix.smul_apply,smul_eq_mul]
      rw [show 2+i.val=i.val+2 by omega,Function.iterate_add_apply]
      have hd := umemuraAug_double_entry m n a j
      change (expDerivative (c (e (Sum.inr j))))^[2] (p (e (Sum.inr j)))=_ at hd
      rw [hd,expDerivative_iterate_C_mul,hcR]
  have hdet:=congrArg Matrix.det he
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₂₁] at hdet
  have hA : A.det=Polynomial.C (-1/2:ℂ) := by simp [A,Matrix.det_fin_two]
  have hD : D.det=(Polynomial.C (1/4:ℂ))^(m+n)*(umemuraMatrix m n (a+2)).det := by
    unfold D
    rw [Matrix.det_smul,Fintype.card_fin]
    congr 1
    exact expWr_shift (umemuraRate m n) (umemuraColumn m n (a+2)) (1/2)
  rw [hA,hD] at hdet
  rw [show expWr (umemuraAugRate m n) (umemuraAugColumn m n a)=expWr c p from (expWr_shift _ _ _).symm]
  exact hdet.trans (by ring)

def umemuraAugFullRate (m n : ℕ) (j : Fin (m+n+3)) : ℂ :=
  umemuraAugRate (m+1) n (finCongr (by omega) j)
def umemuraAugFullColumn (m n : ℕ) (a : ℂ) (j : Fin (m+n+3)) : ℂ[X] :=
  umemuraAugColumn (m+1) n a (finCongr (by omega) j)
def augLastLeft (m n : ℕ) : Fin (m+n+3) := ⟨m+2,by omega⟩
def augLastLeftSmall (m n : ℕ) : Fin (m+n+2) := ⟨m+1,by omega⟩

theorem augLastLeft_above (m n : ℕ) :
    (0:Fin (m+n+3)).succAbove (augLastLeftSmall m n)=augLastLeft m n := by
  apply Fin.ext
  simp [augLastLeft,augLastLeftSmall,succAbove_val_general]

theorem augFullWr (m n : ℕ) (a : ℂ) :
    expWr (umemuraAugFullRate m n) (umemuraAugFullColumn m n a)=
      expWr (umemuraAugRate (m+1) n) (umemuraAugColumn (m+1) n a) := by
  have he : expWrMatrix (umemuraAugFullRate m n) (umemuraAugFullColumn m n a) Fin.val =
      (expWrMatrix (umemuraAugRate (m+1) n) (umemuraAugColumn (m+1) n a) Fin.val).submatrix
        (finCongr (by omega : m+n+3=m+1+n+2)) (finCongr (by omega : m+n+3=m+1+n+2)) := by
    apply Matrix.ext
    intro i j
    rfl
  rw [expWr,he,Matrix.det_submatrix_equiv_self]
  rfl

theorem augDropLeftRate (m n : ℕ) :
    umemuraAugFullRate m n∘(augLastLeft m n).succAbove=umemuraAugRate m n := by
  funext i
  simp only [Function.comp_apply,umemuraAugFullRate,umemuraAugRate,finCongr_apply,Fin.val_cast,
    succAbove_val_general,augLastLeft,Fin.val_mk]
  split_ifs <;> simp_all <;> omega

theorem augDropLeftColumn (m n : ℕ) (a : ℂ) :
    umemuraAugFullColumn m n a∘(augLastLeft m n).succAbove=umemuraAugColumn m n a := by
  funext i
  simp only [Function.comp_apply,umemuraAugFullColumn,umemuraAugColumn,finCongr_apply,Fin.val_cast,
    succAbove_val_general,augLastLeft,Fin.val_mk]
  split_ifs <;> simp_all
  all_goals try omega
  all_goals congr 2 <;> omega

theorem augDropSeedRate (m n : ℕ) (i : Fin (m+n+2)) :
    umemuraAugFullRate m n ((0:Fin (m+n+3)).succAbove i)=
      umemuraRate (m+2) n (finCongr (by omega : m+n+2=(m+2)+n) i) := by
  simp only [umemuraAugFullRate,umemuraAugRate,umemuraRate,finCongr_apply,Fin.val_cast,
    succAbove_val_general,Fin.val_zero,not_lt_zero,ite_false]
  split_ifs <;> simp_all <;> omega

theorem augDropSeedColumn (m n : ℕ) (a : ℂ) (i : Fin (m+n+2)) :
    umemuraAugFullColumn m n a ((0:Fin (m+n+3)).succAbove i)=
      umemuraColumn (m+2) n a (finCongr (by omega : m+n+2=(m+2)+n) i) := by
  simp only [umemuraAugFullColumn,umemuraAugColumn,umemuraColumn,finCongr_apply,Fin.val_cast,
    succAbove_val_general,Fin.val_zero,not_lt_zero,ite_false]
  split_ifs <;> simp_all
  all_goals try omega
  all_goals congr 2 <;> omega

theorem augDropSeedWr (m n : ℕ) (a : ℂ) :
    expWr (umemuraAugFullRate m n∘(0:Fin (m+n+3)).succAbove)
      (umemuraAugFullColumn m n a∘(0:Fin (m+n+3)).succAbove)=(umemuraMatrix (m+2) n a).det := by
  have he : expWrMatrix (umemuraAugFullRate m n∘(0:Fin (m+n+3)).succAbove)
      (umemuraAugFullColumn m n a∘(0:Fin (m+n+3)).succAbove) Fin.val =
      (umemuraMatrix (m+2) n a).submatrix
        (finCongr (by omega : m+n+2=(m+2)+n)) (finCongr (by omega : m+n+2=(m+2)+n)) := by
    apply Matrix.ext
    intro i j
    simp only [expWrMatrix,umemuraMatrix,Matrix.of_apply,Matrix.submatrix_apply,Function.comp_apply,
      finCongr_apply,Fin.val_cast,augDropSeedRate,augDropSeedColumn]
  rw [expWr,he,Matrix.det_submatrix_equiv_self]

theorem augDoubleRate (m n : ℕ) (i : Fin (m+n+1)) :
    umemuraAugFullRate m n ((0:Fin (m+n+3)).succAbove ((augLastLeftSmall m n).succAbove i))=
      umemuraRate (m+1) n (finCongr (by omega : m+n+1=(m+1)+n) i) := by
  simp only [umemuraAugFullRate,umemuraAugRate,umemuraRate,finCongr_apply,Fin.val_cast,succAbove_val_general,
    Fin.val_zero,not_lt_zero,ite_false,augLastLeftSmall,Fin.val_mk]
  split_ifs <;> simp_all <;> omega

theorem augDoubleColumn (m n : ℕ) (a : ℂ) (i : Fin (m+n+1)) :
    umemuraAugFullColumn m n a ((0:Fin (m+n+3)).succAbove ((augLastLeftSmall m n).succAbove i))=
      umemuraColumn (m+1) n a (finCongr (by omega : m+n+1=(m+1)+n) i) := by
  simp only [umemuraAugFullColumn,umemuraAugColumn,umemuraColumn,finCongr_apply,Fin.val_cast,succAbove_val_general,
    Fin.val_zero,not_lt_zero,ite_false,augLastLeftSmall,Fin.val_mk]
  split_ifs <;> simp_all
  all_goals try omega
  all_goals congr 2 <;> omega

theorem augDoubleWr (m n : ℕ) (a : ℂ) :
    expWr (umemuraAugFullRate m n∘(0:Fin (m+n+3)).succAbove∘(augLastLeftSmall m n).succAbove)
      (umemuraAugFullColumn m n a∘(0:Fin (m+n+3)).succAbove∘(augLastLeftSmall m n).succAbove)=
        (umemuraMatrix (m+1) n a).det := by
  have he : expWrMatrix (umemuraAugFullRate m n∘(0:Fin (m+n+3)).succAbove∘(augLastLeftSmall m n).succAbove)
      (umemuraAugFullColumn m n a∘(0:Fin (m+n+3)).succAbove∘(augLastLeftSmall m n).succAbove) Fin.val =
      (umemuraMatrix (m+1) n a).submatrix
        (finCongr (by omega : m+n+1=(m+1)+n)) (finCongr (by omega : m+n+1=(m+1)+n)) := by
    apply Matrix.ext
    intro i j
    simp only [expWrMatrix,umemuraMatrix,Matrix.of_apply,Matrix.submatrix_apply,Function.comp_apply,
      finCongr_apply,Fin.val_cast,augDoubleRate,augDoubleColumn]
  rw [expWr,he,Matrix.det_submatrix_equiv_self]

theorem umemuraAugRate_sum (m n : ℕ) :
    (∑ j,umemuraAugRate m n j)=-(m+2:ℂ)/2 := by
  let e : Fin (m+n+2)≃Fin ((m+2)+n) := finCongr (by omega)
  have he : ∀ i,umemuraAugRate m n i=umemuraRate (m+2) n (e i) := by
    intro i
    rfl
  simp_rw [he]
  rw [Equiv.sum_comp,umemuraRate_sum]
  push_cast
  ring

def augFactor (k : ℕ) : ℂ := (-1/2)*(1/4)^k

theorem augFactor_ne (k : ℕ) : augFactor k≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (by norm_num))
theorem augFactor_succ (k : ℕ) : augFactor (k+1)=augFactor k*(1/4) := by simp [augFactor,pow_succ,mul_assoc]

theorem umemuraAug_doubleWr_factor (m n : ℕ) (a : ℂ) :
    expWr (umemuraAugRate m n) (umemuraAugColumn m n a)=
      Polynomial.C (augFactor (m+n))*(umemuraMatrix m n (a+2)).det := by
  rw [umemuraAug_doubleWr,augFactor,map_mul,map_pow]

/-- Differential Jacobi with one exponential seed; the existing degree-one
Laguerre column gives an actual common gauge factor. -/
theorem umemuraRaw_hirota_11a (m n : ℕ) (a : ℂ) :
    (umemuraMatrix (m+2) n a).det.derivative*(umemuraMatrix m n (a+2)).det-
    (umemuraMatrix (m+2) n a).det*(umemuraMatrix m n (a+2)).det.derivative =
      Polynomial.C (1/4:ℂ)*(umemuraMatrix (m+1) n a).det*(umemuraMatrix (m+1) n (a+2)).det := by
  have h:=expWr_jacobi (umemuraAugFullRate m n) (umemuraAugFullColumn m n a)
    (0:Fin (m+n+3)) (augLastLeftSmall m n) (by simp)
  have hs : (∑ j,umemuraAugFullRate m n ((0:Fin (m+n+3)).succAbove j))=-(m+2:ℂ)/2 := by
    simp_rw [augDropSeedRate]
    rw [Equiv.sum_comp,umemuraRate_sum]
    push_cast
    ring
  have hl : (∑ j,umemuraAugFullRate m n ((augLastLeft m n).succAbove j))=-(m+2:ℂ)/2 := by
    change (∑ j,(umemuraAugFullRate m n∘(augLastLeft m n).succAbove) j)=_
    rw [augDropLeftRate]
    exact umemuraAugRate_sum m n
  rw [augFullWr,augDoubleWr,augLastLeft_above,hs,hl,augDropSeedWr,augDropLeftRate,augDropLeftColumn,
    umemuraAug_doubleWr_factor,umemuraAug_doubleWr_factor] at h
  have hfactor : augFactor (m+1+n)=augFactor (m+n)*(1/4) := by
    rw [show m+1+n=m+n+1 by omega,augFactor_succ]
  rw [hfactor,map_mul,Polynomial.derivative_C_mul] at h
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (augFactor_ne (m+n)))
  linear_combination -h

def umemuraFacprod (m : ℕ) : ℂ :=
    ∏ j ∈ Finset.Ico 1 m, ((2*j+1).factorial:ℂ)/(j.factorial:ℂ)
def umemuraFacstep (m : ℕ) : ℂ := ((2*m+1).factorial:ℂ)/(m.factorial:ℂ)

theorem umemuraFacprod_succ (m : ℕ) :
    umemuraFacprod (m+1)=umemuraFacprod m*umemuraFacstep m := by
  by_cases hm:m=0
  · subst m
    simp [umemuraFacprod,umemuraFacstep]
  · unfold umemuraFacprod umemuraFacstep
    rw [Finset.prod_Ico_succ_top (by omega : 1≤m)]

theorem umemuraFacstep_succ (m : ℕ) :
    umemuraFacstep (m+1)=(2*(2*(m:ℂ)+3))*umemuraFacstep m := by
  unfold umemuraFacstep
  rw [show 2*(m+1)+1=2*m+1+2 by omega,Nat.factorial_succ,Nat.factorial_succ (2*m+1),Nat.factorial_succ m]
  push_cast
  have h0 : (↑m:ℂ)+1≠0 := by exact_mod_cast Nat.succ_ne_zero m
  have h1 : (m.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero m
  field_simp [h0,h1]
  ring

theorem umemuraFacprod_neighbor (m : ℕ) :
    umemuraFacprod (m+2)*umemuraFacprod m =
      2*(2*(m:ℂ)+3)*umemuraFacprod (m+1)^2 := by
  rw [show m+2=m+1+1 by omega,umemuraFacprod_succ,umemuraFacstep_succ,umemuraFacprod_succ m]
  ring

theorem umemuraNormalization_11a (m n : ℕ) :
    umemuraNormalization (m+2) n*umemuraNormalization m n =
      4*(2*(m:ℂ)+3)*umemuraNormalization (m+1) n^2 := by
  change ((-1:ℂ)^(m+2)*2^((m+2+n)*(m+2+n+1)/2)*umemuraFacprod (m+2)*umemuraFacprod n)*
    ((-1:ℂ)^m*2^((m+n)*(m+n+1)/2)*umemuraFacprod m*umemuraFacprod n) =
      4*(2*(m:ℂ)+3)*(((-1:ℂ)^(m+1)*2^((m+1+n)*(m+1+n+1)/2)*umemuraFacprod (m+1)*umemuraFacprod n)^2)
  have h : (2:ℂ)^((m+2+n)*(m+2+n+1)/2)*2^((m+n)*(m+n+1)/2)=
      2*(2^((m+1+n)*(m+1+n+1)/2))^2 := by
    rw [show m+2+n=m+n+2 by omega,show m+1+n=m+n+1 by omega,←pow_add,triangular_neighbor_sum]
    rw [pow_succ,show 2*((m+n+1)*(m+n+2)/2)=((m+n+1)*(m+n+2)/2)*2 by omega,pow_mul]
    ring
  have hs : (-1:ℂ)^(m+2)*(-1)^m=((-1:ℂ)^(m+1))^2 := by
    rw [←pow_add,←pow_mul,show m+2+m=(m+1)*2 by omega]
  calc
    _ = ((-1:ℂ)^(m+2)*(-1)^m)*
      ((2:ℂ)^((m+2+n)*(m+2+n+1)/2)*2^((m+n)*(m+n+1)/2))*
      (umemuraFacprod (m+2)*umemuraFacprod m)*(umemuraFacprod n)^2 := by ring
    _ = _ := by rw [h,hs,umemuraFacprod_neighbor]; ring

theorem umemura_hirota_11a (m n : ℕ) (a : ℂ) :
    (umemura (m+2) n a).derivative*umemura m n (a+2)-
      umemura (m+2) n a*(umemura m n (a+2)).derivative =
      Polynomial.C (2*(m:ℂ)+3)*umemura (m+1) n a*umemura (m+1) n (a+2) := by
  have h:=umemuraRaw_hirota_11a m n a
  have hn:=congrArg Polynomial.C (umemuraNormalization_11a m n)
  simp only [map_mul,map_pow,map_ofNat] at hn
  unfold umemura
  simp only [Polynomial.derivative_C_mul]
  have hc : (4:ℂ[X])*Polynomial.C (1/4:ℂ)=1 := by
    rw [←map_ofNat Polynomial.C,←map_mul]; norm_num
  linear_combination Polynomial.C (umemuraNormalization (m+2) n)*Polynomial.C (umemuraNormalization m n)*h+
    hn*Polynomial.C (1/4:ℂ)*(umemuraMatrix (m+1) n a).det*(umemuraMatrix (m+1) n (a+2)).det+
    hc*Polynomial.C (2*(m:ℂ)+3)*(Polynomial.C (umemuraNormalization (m+1) n))^2*
      (umemuraMatrix (m+1) n a).det*(umemuraMatrix (m+1) n (a+2)).det

end
end LaguerreDiscriminant
