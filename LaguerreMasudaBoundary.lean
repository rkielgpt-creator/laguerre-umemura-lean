module
public import LaguerreMasudaTodaRecurrence
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

theorem laguerre_scaled_left_deriv_same (a : ℂ) (d : ℕ) :
    expDerivative (-1/2) ((laguerre d a).comp (Polynomial.C (1/2:ℂ)*Polynomial.X)) =
      Polynomial.C (-1/2:ℂ)*(laguerre d (a+1)).comp (Polynomial.C (1/2:ℂ)*Polynomial.X) := by
  cases d with
  | zero=>simp [expDerivative,laguerre,genBinom]
  | succ d=>
    unfold expDerivative
    rw [Polynomial.derivative_comp,laguerre_derivative_succ]
    have h := signedLaguerre_pascal ((d+1:ℕ):ℤ) a
    rw [signedLaguerre_nat,signedLaguerre_nat,show ((d+1:ℕ):ℤ)-1=(d:ℤ) by omega,signedLaguerre_nat] at h
    have hc := congrArg (fun p : ℂ[X]=>p.comp (Polynomial.C (1/2:ℂ)*Polynomial.X)) h
    simp only [Polynomial.add_comp] at hc
    simp only [Polynomial.neg_comp,Polynomial.derivative_mul,Polynomial.derivative_C,Polynomial.derivative_X,
      zero_mul,mul_one]
    rw [show Polynomial.C (-1/2:ℂ)= -Polynomial.C (1/2:ℂ) by rw [←map_neg]; congr 1; ring]
    linear_combination -Polynomial.C (1/2:ℂ)*hc

def pureAugRate (m : ℕ) (j : Fin (m+1)) : ℂ :=
  if j.val=0 then 0 else -1/2

def pureAugColumn (m : ℕ) (a : ℂ) (j : Fin (m+1)) : ℂ[X] :=
  if j.val=0 then 1
  else (laguerre (2*(j.val-1)+1) a).comp (Polynomial.C (1/2:ℂ)*Polynomial.X)

theorem pureAugWr (m : ℕ) (a : ℂ) :
    expWr (pureAugRate m) (pureAugColumn m a) =
      Polynomial.C (-1/2:ℂ)^m*(umemuraMatrix m 0 (a+1)).det := by
  let e : Fin 1⊕Fin m≃Fin (m+1) := finSumFinEquiv.trans (finCongr (by omega))
  let A : Matrix (Fin 1) (Fin 1) ℂ[X] := 1
  let B : Matrix (Fin 1) (Fin m) ℂ[X] := Matrix.of fun i j=>
    (expWrMatrix (pureAugRate m) (pureAugColumn m a) Fin.val) (e (Sum.inl i)) (e (Sum.inr j))
  let D : Matrix (Fin m) (Fin m) ℂ[X] :=
    Polynomial.C (-1/2:ℂ) • umemuraMatrix m 0 (a+1)
  have heL (i : Fin 1) : (e (Sum.inl i)).val=0 := by simp [e,Equiv.trans_apply]
  have heZ (i : Fin 1) : e (Sum.inl i)=0 := Fin.ext (by simpa using heL i)
  have heR (i : Fin m) : (e (Sum.inr i)).val=i.val+1 := by simp [e,Equiv.trans_apply]
  have he : (expWrMatrix (pureAugRate m) (pureAugColumn m a) Fin.val).submatrix e e=
      Matrix.fromBlocks A B 0 D := by
    apply Matrix.ext
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · simp [A,expWrMatrix,Matrix.submatrix_apply,pureAugRate,pureAugColumn,heZ,Matrix.one_apply,
        Subsingleton.elim i j]
    · rfl
    · simp only [Matrix.submatrix_apply,expWrMatrix,Matrix.of_apply,heR,heL,
        pureAugRate,pureAugColumn,if_pos rfl,Matrix.fromBlocks_apply₂₁,Matrix.zero_apply]
      simp only [if_true]
      rw [Function.iterate_succ_apply,show expDerivative 0 (1:ℂ[X])=0 by simp [expDerivative],expDerivative_iterate_zero]
    · simp only [Matrix.submatrix_apply,expWrMatrix,Matrix.of_apply,heR,pureAugRate,pureAugColumn,
        Matrix.fromBlocks_apply₂₂,D,Matrix.smul_apply,smul_eq_mul,umemuraMatrix,umemuraRate,umemuraColumn]
      have hj:=j.isLt
      rw [if_neg (by omega),if_neg (by omega),if_pos hj,if_pos hj,
        Function.iterate_add_apply,Function.iterate_one,show j.val+1-1=j.val by omega,
        laguerre_scaled_left_deriv_same,expDerivative_iterate_C_mul]
  have hdet:=congrArg Matrix.det he
  rw [Matrix.det_submatrix_equiv_self,Matrix.det_fromBlocks_zero₂₁,show A.det=1 by simp [A],one_mul,
    show D.det=Polynomial.C (-1/2:ℂ)^m*(umemuraMatrix m 0 (a+1)).det by
      dsimp [D]
      rw [Matrix.det_smul,Fintype.card_fin]] at hdet
  exact hdet

theorem pureAugRate_sum (m : ℕ) : (∑ j,pureAugRate m j)=-(m:ℂ)/2 := by
  rw [Fin.sum_univ_succ]
  simp [pureAugRate]
  ring

theorem pureDropSeedRate (m : ℕ) :
    pureAugRate m∘(0:Fin (m+1)).succAbove=umemuraRate m 0 := by
  funext i
  have hi:=i.isLt
  simp [pureAugRate,umemuraRate,Fin.succAbove_zero,hi]

theorem pureDropSeedColumn (m : ℕ) (a : ℂ) :
    pureAugColumn m a∘(0:Fin (m+1)).succAbove=umemuraColumn m 0 a := by
  funext i
  have hi:=i.isLt
  simp [pureAugColumn,umemuraColumn,Fin.succAbove_zero,hi]

theorem pureDropLastRate (m : ℕ) :
    pureAugRate (m+1)∘(Fin.last (m+1)).succAbove=pureAugRate m := by
  funext i
  simp [pureAugRate,Fin.succAbove_last]

theorem pureDropLastColumn (m : ℕ) (a : ℂ) :
    pureAugColumn (m+1) a∘(Fin.last (m+1)).succAbove=pureAugColumn m a := by
  funext i
  simp [pureAugColumn,Fin.succAbove_last]

theorem pureDoubleRate (m : ℕ) :
    pureAugRate (m+1)∘(0:Fin (m+2)).succAbove∘(Fin.last m).succAbove=umemuraRate m 0 := by
  rw [←Function.comp_assoc,pureDropSeedRate]
  funext i
  simp [umemuraRate,Fin.succAbove_last,i.isLt]

theorem pureDoubleColumn (m : ℕ) (a : ℂ) :
    pureAugColumn (m+1) a∘(0:Fin (m+2)).succAbove∘(Fin.last m).succAbove=umemuraColumn m 0 a := by
  rw [←Function.comp_assoc,pureDropSeedColumn]
  funext i
  simp [umemuraColumn,Fin.succAbove_last,i.isLt]

theorem pureRawBoundaryDerivative (m : ℕ) (a : ℂ) :
    2*((umemuraMatrix (m+1) 0 a).det.derivative*(umemuraMatrix m 0 (a+1)).det-
      (umemuraMatrix (m+1) 0 a).det*(umemuraMatrix m 0 (a+1)).det.derivative)=
    (umemuraMatrix (m+1) 0 a).det*(umemuraMatrix m 0 (a+1)).det-
    (umemuraMatrix (m+1) 0 (a+1)).det*(umemuraMatrix m 0 a).det := by
  have h:=expWr_jacobi (pureAugRate (m+1)) (pureAugColumn (m+1) a)
    (0:Fin (m+2)) (Fin.last m) (by simp)
  have hL : (0:Fin (m+2)).succAbove (Fin.last m)=Fin.last (m+1) := by
    apply Fin.ext
    simp [succAbove_val_general]
  have hs : (∑ j,pureAugRate (m+1) ((0:Fin (m+2)).succAbove j))=-(m+1:ℂ)/2 := by
    change (∑ j,(pureAugRate (m+1)∘(0:Fin (m+2)).succAbove) j)=_
    rw [pureDropSeedRate]
    simpa [Nat.cast_add] using umemuraRate_sum (m+1) 0
  have hl : (∑ j,pureAugRate (m+1) ((Fin.last (m+1)).succAbove j))=-(m:ℂ)/2 := by
    change (∑ j,(pureAugRate (m+1)∘(Fin.last (m+1)).succAbove) j)=_
    rw [pureDropLastRate,pureAugRate_sum]
  rw [hL,hs,hl,pureDoubleRate,pureDoubleColumn,pureDropSeedRate,pureDropSeedColumn,
    pureDropLastRate,pureDropLastColumn,pureAugWr,pureAugWr] at h
  change _ = _ at h
  simp only [expWr,expWrMatrix,umemuraMatrix,pow_succ,←map_pow,Polynomial.derivative_C_mul,map_mul] at h
  rw [map_pow] at h
  have hc : (Polynomial.C (-1/2:ℂ))^m≠0 := pow_ne_zero _ (Polynomial.C_ne_zero.mpr (by norm_num))
  have h1 : Polynomial.C (-((m:ℂ)+1)/2)-Polynomial.C (-(m:ℂ)/2)=Polynomial.C (-1/2:ℂ) := by
    rw [←map_sub]; congr 1; ring
  have h2 : Polynomial.C (-1/2:ℂ)*2= -1 := by
    rw [←map_ofNat Polynomial.C,←map_mul]; norm_num
  apply mul_left_cancel₀ hc
  simp only [umemuraMatrix]
  linear_combination -2*h-h1*2*(Polynomial.C (-1/2:ℂ))^m*
    (Matrix.of fun i j=>(expDerivative (umemuraRate (m+1) 0 j))^[i.val] (umemuraColumn (m+1) 0 a j)).det*
    (Matrix.of fun i j=>(expDerivative (umemuraRate m 0 j))^[i.val] (umemuraColumn m 0 (a+1) j)).det-
    h2*(Polynomial.C (-1/2:ℂ))^m*
    (Matrix.of fun i j=>(expDerivative (umemuraRate (m+1) 0 j))^[i.val] (umemuraColumn (m+1) 0 a j)).det*
    (Matrix.of fun i j=>(expDerivative (umemuraRate m 0 j))^[i.val] (umemuraColumn m 0 (a+1) j)).det+
    h2*(Polynomial.C (-1/2:ℂ))^m*
    (Matrix.of fun i j=>(expDerivative (umemuraRate (m+1) 0 j))^[i.val] (umemuraColumn (m+1) 0 (a+1) j)).det*
    (Matrix.of fun i j=>(expDerivative (umemuraRate m 0 j))^[i.val] (umemuraColumn m 0 a j)).det

/-- One-stack boundary Wronskian identity from the constant-seed
augmentation. The first argument is the actual published odd Laguerre Wronskian. -/
theorem masudaBoundaryFirst (m : ℕ) (r : ℂ) :
    2*masudaW (Rm (m+1) 0 r) (Rm m 0 r) =
      Rm (m+1) 0 r*Rm m 0 r-Rm (m+1) 0 (r-1)*Rm m 0 (r+1) := by
  let a:ℂ := -r-((m+1:ℕ):ℂ)
  have h:=pureRawBoundaryDerivative m a
  unfold masudaW Rm masudaPolynomial umemura
  have h1 : -r-((m+1+0:ℕ):ℂ)=a := by simp [a]
  have h2 : -r-((m+0:ℕ):ℂ)=a+1 := by dsimp [a]; push_cast; ring
  have h3 : -(r-1)-((m+1+0:ℕ):ℂ)=a+1 := by dsimp [a]; push_cast; ring
  have h4 : -(r+1)-((m+0:ℕ):ℂ)=a := by dsimp [a]; push_cast; ring
  rw [h1,h2,h3,h4]
  simp only [Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add]
  linear_combination Polynomial.C ((masudaBridgeFactor (m+1) 0)⁻¹)*Polynomial.C ((masudaBridgeFactor m 0)⁻¹)*
    Polynomial.C (umemuraNormalization (m+1) 0)*Polynomial.C (umemuraNormalization m 0)*h

theorem masudaW_comp_negX (f g : ℂ[X]) :
    (masudaW f g).comp (-Polynomial.X)= -masudaW (f.comp (-Polynomial.X)) (g.comp (-Polynomial.X)) := by
  unfold masudaW
  simp [Polynomial.sub_comp,Polynomial.mul_comp,Polynomial.derivative_comp]
  ring

theorem masudaBoundarySecond (m : ℕ) (r : ℂ) :
    2*masudaW (Rm (m+1) 0 r) (Rm m 0 r) =
      Rm (m+1) 0 (r+1)*Rm m 0 (r-1)-Rm (m+1) 0 r*Rm m 0 r := by
  have h:=congrArg (fun p:ℂ[X]=>p.comp (-Polynomial.X)) (masudaBoundaryFirst m (-r))
  simp only [Rm] at h
  rw [show -r-1=-(r+1) by ring,show -r+1=-(r-1) by ring] at h
  simp only [Polynomial.sub_comp,Polynomial.mul_comp,Polynomial.ofNat_comp,masudaW_comp_negX,masudaPolynomial_neg_comp] at h
  unfold masudaW at h ⊢
  simp only [masudaS,Polynomial.derivative_C_mul] at h
  change _ = _
  apply mul_left_cancel₀ (mul_ne_zero (masudaS_ne (m+1) 0) (masudaS_ne m 0))
  unfold masudaS
  linear_combination -h

theorem masudaBoundaryHirota (m : ℕ) (r : ℂ) :
    4*masudaW (Rm (m+1) 0 r) (Rm m 0 r) =
      Rm (m+1) 0 (r+1)*Rm m 0 (r-1)-Rm (m+1) 0 (r-1)*Rm m 0 (r+1) := by
  linear_combination masudaBoundaryFirst m r+masudaBoundarySecond m r

theorem masudaBoundaryProduct (m : ℕ) (r : ℂ) :
    2*Rm (m+1) 0 r*Rm m 0 r =
      Rm (m+1) 0 (r+1)*Rm m 0 (r-1)+Rm (m+1) 0 (r-1)*Rm m 0 (r+1) := by
  linear_combination masudaBoundarySecond m r-masudaBoundaryFirst m r

end
end LaguerreDiscriminant
