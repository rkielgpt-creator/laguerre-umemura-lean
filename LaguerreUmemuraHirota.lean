module
public import LaguerreWronskianJacobi
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

def umemuraFullRate (m n : ℕ) (i : Fin (m+n+2)) : ℂ :=
  umemuraRate (m+1) (n+1) (finCongr (by omega) i)

def umemuraFullColumn (m n : ℕ) (a : ℂ) (i : Fin (m+n+2)) : ℂ[X] :=
  umemuraColumn (m+1) (n+1) a (finCongr (by omega) i)

def umemuraRemoveTop (m n : ℕ) : Fin (m+n+2) := ⟨m,by omega⟩

def umemuraRemoveBottom (m n : ℕ) : Fin (m+n+1) := Fin.last (m+n)

theorem umemuraRemoveBottom_last (m n : ℕ) :
    (umemuraRemoveTop m n).succAbove (umemuraRemoveBottom m n)=Fin.last (m+n+1) := by
  apply Fin.ext
  simp [umemuraRemoveTop,umemuraRemoveBottom,succAbove_val_general]

theorem umemuraFullWr (m n : ℕ) (a : ℂ) :
    expWr (umemuraFullRate m n) (umemuraFullColumn m n a)=(umemuraMatrix (m+1) (n+1) a).det := by
  have he : expWrMatrix (umemuraFullRate m n) (umemuraFullColumn m n a) Fin.val =
    (umemuraMatrix (m+1) (n+1) a).submatrix
      (finCongr (by omega : m+n+2=(m+1)+(n+1))) (finCongr (by omega : m+n+2=(m+1)+(n+1))) := by
    ext i j
    rfl
  rw [expWr,he,Matrix.det_submatrix_equiv_self]

theorem umemuraTopMinorRate (m n : ℕ) :
    umemuraFullRate m n∘(umemuraRemoveTop m n).succAbove=umemuraRate m (n+1) := by
  funext i
  simp only [umemuraFullRate,umemuraRemoveTop,umemuraRate,Function.comp_apply,
     finCongr_apply,Fin.val_cast,succAbove_val_general,Fin.val_mk]
  split_ifs <;> simp_all <;> omega

theorem umemuraTopMinorColumn (m n : ℕ) (a : ℂ) :
    umemuraFullColumn m n a∘(umemuraRemoveTop m n).succAbove=umemuraColumn m (n+1) a := by
  funext i
  simp only [umemuraFullColumn,umemuraRemoveTop,umemuraColumn,Function.comp_apply,
     finCongr_apply,Fin.val_cast,succAbove_val_general,Fin.val_mk]
  split_ifs <;> simp_all
  all_goals try omega
  all_goals congr 2 <;> omega

theorem umemuraBottomMinorRate (m n : ℕ) (i : Fin (m+n+1)) :
    umemuraFullRate m n ((Fin.last (m+n+1)).succAbove i)=
      umemuraRate (m+1) n (finCongr (by omega : m+n+1=(m+1)+n) i) := by
  simp [umemuraFullRate,umemuraRate,Fin.succAbove_last]

theorem umemuraBottomMinorColumn (m n : ℕ) (a : ℂ) (i : Fin (m+n+1)) :
    umemuraFullColumn m n a ((Fin.last (m+n+1)).succAbove i)=
      umemuraColumn (m+1) n a (finCongr (by omega : m+n+1=(m+1)+n) i) := by
  simp [umemuraFullColumn,umemuraColumn,Fin.succAbove_last]

theorem umemuraDoubleMinorRate (m n : ℕ) :
    umemuraFullRate m n∘(umemuraRemoveTop m n).succAbove∘(umemuraRemoveBottom m n).succAbove =
        umemuraRate m n := by
  rw [←Function.comp_assoc,umemuraTopMinorRate]
  funext i
  simp [umemuraRemoveBottom,umemuraRate,Fin.succAbove_last]

theorem umemuraDoubleMinorColumn (m n : ℕ) (a : ℂ) :
    umemuraFullColumn m n a∘(umemuraRemoveTop m n).succAbove∘(umemuraRemoveBottom m n).succAbove =
        umemuraColumn m n a := by
  rw [←Function.comp_assoc,umemuraTopMinorColumn]
  funext i
  simp [umemuraRemoveBottom,umemuraColumn,Fin.succAbove_last]

theorem umemuraRate_sum (m n : ℕ) :
    (∑ i,umemuraRate m n i)=-(m:ℂ)/2 := by
  rw [Fin.sum_univ_add]
  simp [umemuraRate,Nat.not_lt.mpr (Nat.le_add_right m _)]
  ring

theorem umemuraBottomWr (m n : ℕ) (a : ℂ) :
    expWr (umemuraFullRate m n∘(Fin.last (m+n+1)).succAbove)
      (umemuraFullColumn m n a∘(Fin.last (m+n+1)).succAbove)=(umemuraMatrix (m+1) n a).det := by
  have he : expWrMatrix (umemuraFullRate m n∘(Fin.last (m+n+1)).succAbove)
      (umemuraFullColumn m n a∘(Fin.last (m+n+1)).succAbove) Fin.val =
      (umemuraMatrix (m+1) n a).submatrix
        (finCongr (by omega : m+n+1=(m+1)+n)) (finCongr (by omega : m+n+1=(m+1)+n)) := by
    ext i j
    simp only [expWrMatrix,umemuraMatrix,Matrix.of_apply,Matrix.submatrix_apply,Function.comp_apply,
      finCongr_apply,Fin.val_cast,umemuraBottomMinorRate,umemuraBottomMinorColumn]
  rw [expWr,he,Matrix.det_submatrix_equiv_self]

/-- Exact common-Wronskian derivative identity before the monic scalars. -/
theorem umemuraRaw_hirota_8a (m n : ℕ) (a : ℂ) :
    (umemuraMatrix (m+1) (n+1) a).det*(umemuraMatrix m n a).det =
      (umemuraMatrix m (n+1) a).det.derivative*(umemuraMatrix (m+1) n a).det-
      (umemuraMatrix (m+1) n a).det.derivative*(umemuraMatrix m (n+1) a).det+
      Polynomial.C (1/2:ℂ)*(umemuraMatrix m (n+1) a).det*(umemuraMatrix (m+1) n a).det := by
  have h := expWr_jacobi (umemuraFullRate m n) (umemuraFullColumn m n a)
    (umemuraRemoveTop m n) (umemuraRemoveBottom m n) (by simp [umemuraRemoveTop,umemuraRemoveBottom])
  have hTop : (∑ j,umemuraFullRate m n ((umemuraRemoveTop m n).succAbove j))=-(m:ℂ)/2 := by
    change (∑ j,(umemuraFullRate m n∘(umemuraRemoveTop m n).succAbove) j)=_
    rw [umemuraTopMinorRate]
    exact umemuraRate_sum m (n+1)
  have hBot : (∑ j,umemuraFullRate m n ((Fin.last (m+n+1)).succAbove j))=-(m+1:ℂ)/2 := by
    simp_rw [umemuraBottomMinorRate]
    rw [Equiv.sum_comp,umemuraRate_sum]
    push_cast
    ring
  rw [umemuraFullWr,umemuraDoubleMinorRate,umemuraDoubleMinorColumn,umemuraRemoveBottom_last,
    hTop,hBot,umemuraTopMinorRate,umemuraTopMinorColumn,umemuraBottomWr] at h
  simp only [expWr,expWrMatrix,umemuraMatrix] at h ⊢
  have hC : Polynomial.C (-(m:ℂ)/2)-Polynomial.C (-(m+1:ℂ)/2)=Polynomial.C (1/2:ℂ) := by
    rw [←map_sub]
    congr 1
    ring
  linear_combination h+hC*(Matrix.of fun i j=>(expDerivative (umemuraRate m (n+1) j))^[i.val] (umemuraColumn m (n+1) a j)).det*
    (Matrix.of fun i j=>(expDerivative (umemuraRate (m+1) n j))^[i.val] (umemuraColumn (m+1) n a j)).det

theorem triangular_neighbor_sum (k : ℕ) :
    (k+2)*(k+3)/2+k*(k+1)/2=2*((k+1)*(k+2)/2)+1 := by
  have h1:=masudaD_twice (k+2) 0
  have h2:=masudaD_twice k 0
  have h3:=masudaD_twice (k+1) 0
  simp [masudaD] at h1 h2 h3
  have hh : (k+2)*(k+2+1)+k*(k+1)=2*((k+1)*(k+1+1))+2 := by ring
  rw [←h1,←h2,←h3] at hh
  change (k+2)*(k+2+1)/2+k*(k+1)/2=2*((k+1)*(k+1+1)/2)+1
  omega

theorem umemuraNormalization_hirota (m n : ℕ) :
    umemuraNormalization (m+1) (n+1)*umemuraNormalization m n =
      2*umemuraNormalization m (n+1)*umemuraNormalization (m+1) n := by
  unfold umemuraNormalization
  have hs : (m+1+(n+1))*(m+1+(n+1)+1)/2+(m+n)*(m+n+1)/2 =
      (m+(n+1))*(m+(n+1)+1)/2+((m+1)+n)*((m+1)+n+1)/2+1 := by
    have h:=triangular_neighbor_sum (m+n)
    rw [show m+1+(n+1)=m+n+2 by omega,show m+(n+1)=m+n+1 by omega,show m+1+n=m+n+1 by omega]
    change (m+n+2)*(m+n+3)/2+(m+n)*(m+n+1)/2 =
      (m+n+1)*(m+n+2)/2+(m+n+1)*(m+n+2)/2+1
    omega
  have hp : (2:ℂ)^((m+1+(n+1))*(m+1+(n+1)+1)/2)*2^((m+n)*(m+n+1)/2) =
      2*(2^((m+(n+1))*(m+(n+1)+1)/2)*2^(((m+1)+n)*((m+1)+n+1)/2)) := by
    rw [←pow_add,hs,pow_succ,pow_add]
    ring
  -- All row-factorial products and signs occur exactly once on each side.
  linear_combination hp*((-1:ℂ)^(m+1)*(-1)^m)*
    (∏ j ∈ Finset.Ico 1 (m+1), ((2*j+1).factorial:ℂ)/(j.factorial:ℂ))*
    (∏ j ∈ Finset.Ico 1 m, ((2*j+1).factorial:ℂ)/(j.factorial:ℂ))*
    (∏ j ∈ Finset.Ico 1 (n+1), ((2*j+1).factorial:ℂ)/(j.factorial:ℂ))*
    (∏ j ∈ Finset.Ico 1 n, ((2*j+1).factorial:ℂ)/(j.factorial:ℂ))

/-- Clarkson-Dunning-Mitchell (A.8a) for the actual published monic
Umemura polynomials, including all zero adjacent indices. -/
theorem umemura_hirota_8a (m n : ℕ) (a : ℂ) :
    2*((umemura (m+1) n a).derivative*umemura m (n+1) a-
      umemura (m+1) n a*(umemura m (n+1) a).derivative)=
      umemura (m+1) n a*umemura m (n+1) a-
      umemura (m+1) (n+1) a*umemura m n a := by
  have h:=umemuraRaw_hirota_8a m n a
  have hn:=congrArg Polynomial.C (umemuraNormalization_hirota m n)
  simp only [map_mul,map_ofNat] at hn
  unfold umemura
  simp only [Polynomial.derivative_C_mul]
  have hhalf : (2:ℂ[X])*Polynomial.C (1/2:ℂ)=1 := by
    rw [←map_ofNat Polynomial.C,←map_mul]
    norm_num
  linear_combination 2*Polynomial.C (umemuraNormalization m (n+1))*
    Polynomial.C (umemuraNormalization (m+1) n)*h+
    hn*(umemuraMatrix (m+1) (n+1) a).det*(umemuraMatrix m n a).det+
    hhalf*Polynomial.C (umemuraNormalization m (n+1))*Polynomial.C (umemuraNormalization (m+1) n)*
      (umemuraMatrix m (n+1) a).det*(umemuraMatrix (m+1) n a).det

theorem umemura_hirota_8b (m n : ℕ) (a : ℂ) :
    2*((umemura (m+1) n a).derivative*umemura m (n+1) a-
      umemura (m+1) n a*(umemura m (n+1) a).derivative)=
      umemura (m+1) (n+1) (a-2)*umemura m n (a+2)-
      umemura (m+1) n a*umemura m (n+1) a := by
  let b:ℂ := -a-2*(m+n+1:ℕ)
  have h:=umemura_hirota_8a n m b
  rw [umemura_reflect (n+1) m b,umemura_reflect n (m+1) b,
    umemura_reflect (n+1) (m+1) b,umemura_reflect n m b] at h
  have h1 : -b-2*((n+1+m:ℕ):ℂ)=a := by dsimp [b]; push_cast; ring
  have h2 : -b-2*((n+(m+1):ℕ):ℂ)=a := by dsimp [b]; push_cast; ring
  have h3 : -b-2*((n+1+(m+1):ℕ):ℂ)=a-2 := by dsimp [b]; push_cast; ring
  have h4 : -b-2*((n+m:ℕ):ℂ)=a+2 := by dsimp [b]; push_cast; ring
  rw [h1,h2,h3,h4] at h
  linear_combination -h

theorem umemura_hirota_9a (m n : ℕ) (a : ℂ) :
    4*((umemura (m+1) n a).derivative*umemura m (n+1) a-
      umemura (m+1) n a*(umemura m (n+1) a).derivative)=
      umemura (m+1) (n+1) (a-2)*umemura m n (a+2)-
      umemura (m+1) (n+1) a*umemura m n a := by
  linear_combination umemura_hirota_8a m n a+umemura_hirota_8b m n a

theorem umemura_product_10a (m n : ℕ) (a : ℂ) :
    2*umemura (m+1) n a*umemura m (n+1) a =
      umemura (m+1) (n+1) a*umemura m n a+
      umemura (m+1) (n+1) (a-2)*umemura m n (a+2) := by
  linear_combination umemura_hirota_8b m n a-umemura_hirota_8a m n a

end
end LaguerreDiscriminant
