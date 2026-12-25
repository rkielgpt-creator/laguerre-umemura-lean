module
public import LaguerreMasudaSymmetry
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

def masudaD (m n : ℕ) : ℕ := (m*(m+1)+n*(n+1))/2
def masudaS (m n : ℕ) : ℂ[X] := Polynomial.C ((-1:ℂ)^(masudaD m n))

theorem masudaS_ne (m n : ℕ) : masudaS m n≠0 := by
  exact Polynomial.C_ne_zero.mpr (pow_ne_zero _ (by norm_num))

theorem masudaD_twice (m n : ℕ) : 2*masudaD m n=m*(m+1)+n*(n+1) := by
  rw [masudaD,←umemura_degree m n 0]
  exact umemura_degree_triangular _ _ _

theorem masudaD_switch1 (m n : ℕ) :
    masudaD m (n+2)+masudaD (m+1) n =
      masudaD m (n+1)+masudaD (m+1) (n+1)+1 := by
  have h1:=masudaD_twice m (n+2)
  have h2:=masudaD_twice (m+1) n
  have h3:=masudaD_twice m (n+1)
  have h4:=masudaD_twice (m+1) (n+1)
  nlinarith
theorem masudaD_switch2 (m n : ℕ) :
    masudaD (m+1) (n+2)+masudaD m n =
      masudaD m (n+1)+masudaD (m+1) (n+1)+1 := by
  have h1:=masudaD_twice (m+1) (n+2)
  have h2:=masudaD_twice m n
  have h3:=masudaD_twice m (n+1)
  have h4:=masudaD_twice (m+1) (n+1)
  nlinarith

theorem masudaS_switch1 (m n : ℕ) :
    masudaS m (n+2)*masudaS (m+1) n =
      -(masudaS m (n+1)*masudaS (m+1) (n+1)) := by
  simp only [masudaS,←map_mul,←pow_add,masudaD_switch1,pow_succ,mul_neg,mul_one,map_neg]

theorem masudaS_switch2 (m n : ℕ) :
    masudaS (m+1) (n+2)*masudaS m n =
      -(masudaS m (n+1)*masudaS (m+1) (n+1)) := by
  simp only [masudaS,←map_mul,←pow_add,masudaD_switch2,pow_succ,mul_neg,mul_one,map_neg]

theorem masudaPolynomial_neg_param (m n : ℕ) (r : ℂ) :
    masudaPolynomial m n (-r)=masudaS m n*masudaPolynomial n m r := by
  simpa [masudaS,masudaD,Nat.add_comm] using masudaPolynomial_reflect_parameter n m r

theorem masudaPolynomial_bilinear_46_third (m n : ℕ) (r : ℂ) :
    (Polynomial.C (1/2:ℂ)*Polynomial.X)*masudaPolynomial (m+1) (n+1) (r-2)*
      masudaPolynomial (m+1) n (r+1) =
      Polynomial.C (2*(m:ℂ)+3)*masudaPolynomial (m+2) n r*
        masudaPolynomial m (n+1) (r-1)-
      Polynomial.C (r+(m:ℂ)-(n:ℂ))*masudaPolynomial (m+1) n (r-1)*
        masudaPolynomial (m+1) (n+1) r := by
  have h:=masudaPolynomial_bilinear_417 n m (-r)
  rw [show -r+2=-(r-2) by ring,show -r-1=-(r+1) by ring,show -r+1=-(r-1) by ring] at h
  simp only [masudaPolynomial_neg_param] at h
  have hc1 : Polynomial.C (-(2*(m:ℂ)+3))=-(Polynomial.C (2*(m:ℂ)+3)) := map_neg _ _
  have hc2 : Polynomial.C (-r+(n:ℂ)-(m:ℂ))=-(Polynomial.C (r+(m:ℂ)-(n:ℂ))) := by
    rw [←map_neg]
    congr 1
    ring
  rw [hc1,hc2] at h
  apply mul_left_cancel₀ (mul_ne_zero (masudaS_ne n (m+1)) (masudaS_ne (n+1) (m+1)))
  have hs:=masudaS_switch1 n m
  linear_combination h-hs*Polynomial.C (2*(m:ℂ)+3)*masudaPolynomial (m+2) n r*masudaPolynomial m (n+1) (r-1)

theorem masudaPolynomial_bilinear_46_fourth (m n : ℕ) (r : ℂ) :
    (Polynomial.C (1/2:ℂ)*Polynomial.X)*masudaPolynomial (m+1) (n+1) (r-2)*
      masudaPolynomial (m+1) n (r+1) =
      Polynomial.C (2*(m:ℂ)+3)*masudaPolynomial (m+2) (n+1) (r-1)*
        masudaPolynomial m n r-
      Polynomial.C (r-(m:ℂ)-(n:ℂ)-3)*masudaPolynomial (m+1) n (r-1)*
        masudaPolynomial (m+1) (n+1) r := by
  have h:=masudaPolynomial_bilinear_46_first n m (-r)
  rw [show -r+2=-(r-2) by ring,show -r-1=-(r+1) by ring,show -r+1=-(r-1) by ring] at h
  simp only [masudaPolynomial_neg_param] at h
  have hc1 : Polynomial.C (-(2*(m:ℂ)+3))=-(Polynomial.C (2*(m:ℂ)+3)) := map_neg _ _
  have hc2 : Polynomial.C (-r+(n:ℂ)+(m:ℂ)+3)=-(Polynomial.C (r-(m:ℂ)-(n:ℂ)-3)) := by
    rw [←map_neg]
    congr 1
    ring
  rw [hc1,hc2] at h
  apply mul_left_cancel₀ (mul_ne_zero (masudaS_ne n (m+1)) (masudaS_ne (n+1) (m+1)))
  have hs:=masudaS_switch2 n m
  linear_combination h-hs*Polynomial.C (2*(m:ℂ)+3)*masudaPolynomial (m+2) (n+1) (r-1)*masudaPolynomial m n r

theorem masudaPolynomial_neg_comp (m n : ℕ) (r : ℂ) :
    (masudaPolynomial m n (-r)).comp (-Polynomial.X)=masudaS m n*masudaPolynomial m n r := by
  rw [masudaPolynomial_neg_param,Polynomial.mul_comp,masudaS,Polynomial.C_comp,masudaPolynomial_exchange_comp]

theorem masudaPolynomial_bilinear_46_fifth (m n : ℕ) (r : ℂ) :
    (Polynomial.C (1/2:ℂ)*Polynomial.X)*masudaPolynomial (m+1) (n+1) (r-2)*
      masudaPolynomial m (n+1) (r+1) =
      Polynomial.C (-(2*(n:ℂ)+3))*masudaPolynomial (m+1) (n+2) (r-1)*
        masudaPolynomial m n r+
      Polynomial.C (r-(m:ℂ)-(n:ℂ)-3)*masudaPolynomial m (n+1) (r-1)*
        masudaPolynomial (m+1) (n+1) r := by
  have h:=congrArg (fun p : ℂ[X]=>p.comp (-Polynomial.X)) (masudaPolynomial_bilinear_46_first m n (-r))
  rw [show -r+2=-(r-2) by ring,show -r-1=-(r+1) by ring,show -r+1=-(r-1) by ring] at h
  simp only [Polynomial.add_comp,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_comp,masudaPolynomial_neg_comp] at h
  have hc2 : Polynomial.C (-r+(m:ℂ)+(n:ℂ)+3)=-(Polynomial.C (r-(m:ℂ)-(n:ℂ)-3)) := by
    rw [←map_neg]; congr 1; ring
  rw [hc2] at h
  apply mul_left_cancel₀ (mul_ne_zero (masudaS_ne m (n+1)) (masudaS_ne (m+1) (n+1)))
  have hs:=masudaS_switch2 m n
  linear_combination -h-hs*Polynomial.C (-(2*(n:ℂ)+3))*masudaPolynomial (m+1) (n+2) (r-1)*masudaPolynomial m n r

theorem masudaPolynomial_bilinear_46_sixth (m n : ℕ) (r : ℂ) :
    (Polynomial.C (1/2:ℂ)*Polynomial.X)*masudaPolynomial (m+1) (n+1) (r-2)*
      masudaPolynomial m (n+1) (r+1) =
      Polynomial.C (-(2*(n:ℂ)+3))*masudaPolynomial m (n+2) r*
        masudaPolynomial (m+1) n (r-1)+
      Polynomial.C (r-(m:ℂ)+(n:ℂ))*masudaPolynomial m (n+1) (r-1)*
        masudaPolynomial (m+1) (n+1) r := by
  have h:=congrArg (fun p : ℂ[X]=>p.comp (-Polynomial.X)) (masudaPolynomial_bilinear_417 m n (-r))
  rw [show -r+2=-(r-2) by ring,show -r-1=-(r+1) by ring,show -r+1=-(r-1) by ring] at h
  simp only [Polynomial.add_comp,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_comp,masudaPolynomial_neg_comp] at h
  have hc2 : Polynomial.C (-r+(m:ℂ)-(n:ℂ))=-(Polynomial.C (r-(m:ℂ)+(n:ℂ))) := by
    rw [←map_neg]; congr 1; ring
  rw [hc2] at h
  apply mul_left_cancel₀ (mul_ne_zero (masudaS_ne m (n+1)) (masudaS_ne (m+1) (n+1)))
  have hs:=masudaS_switch1 m n
  linear_combination -h-hs*Polynomial.C (-(2*(n:ℂ)+3))*masudaPolynomial m (n+2) r*masudaPolynomial (m+1) n (r-1)

theorem masudaS_symm (m n : ℕ) : masudaS m n=masudaS n m := by
  simp [masudaS,masudaD,Nat.add_comm]

theorem masudaPolynomial_bilinear_46_seventh (m n : ℕ) (r : ℂ) :
    (Polynomial.C (1/2:ℂ)*Polynomial.X)*masudaPolynomial (m+1) (n+1) r*
      masudaPolynomial (m+1) n (r-3) =
      Polynomial.C (2*(m:ℂ)+3)*masudaPolynomial (m+2) n (r-2)*
        masudaPolynomial m (n+1) (r-1)-
      Polynomial.C (r-(m:ℂ)+(n:ℂ)-2)*masudaPolynomial (m+1) n (r-1)*
        masudaPolynomial (m+1) (n+1) (r-2) := by
  have h:=congrArg (fun p : ℂ[X]=>p.comp (-Polynomial.X)) (masudaPolynomial_bilinear_46_third m n (2-r))
  rw [show 2-r-2=-r by ring,show 2-r+1=-(r-3) by ring,show 2-r=-(r-2) by ring,show -(r-2)-1=-(r-1) by ring] at h
  simp only [Polynomial.sub_comp,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_comp,masudaPolynomial_neg_comp] at h
  have hc2 : Polynomial.C (-(r-2)+(m:ℂ)-(n:ℂ))=-(Polynomial.C (r-(m:ℂ)+(n:ℂ)-2)) := by
    rw [←map_neg]; congr 1; ring
  rw [hc2] at h
  apply mul_left_cancel₀ (mul_ne_zero (masudaS_ne (m+1) n) (masudaS_ne (m+1) (n+1)))
  have hs:=masudaS_switch1 n m
  rw [masudaS_symm n (m+2),masudaS_symm (n+1) m,masudaS_symm n (m+1),masudaS_symm (n+1) (m+1)] at hs
  linear_combination -h-hs*Polynomial.C (2*(m:ℂ)+3)*masudaPolynomial (m+2) n (r-2)*masudaPolynomial m (n+1) (r-1)

theorem masudaPolynomial_bilinear_46_eighth (m n : ℕ) (r : ℂ) :
    (Polynomial.C (1/2:ℂ)*Polynomial.X)*masudaPolynomial (m+1) (n+1) r*
      masudaPolynomial (m+1) n (r-3) =
      Polynomial.C (2*(m:ℂ)+3)*masudaPolynomial (m+2) (n+1) (r-1)*
        masudaPolynomial m n (r-2)-
      Polynomial.C (r+(m:ℂ)+(n:ℂ)+1)*masudaPolynomial (m+1) n (r-1)*
        masudaPolynomial (m+1) (n+1) (r-2) := by
  have h:=congrArg (fun p : ℂ[X]=>p.comp (-Polynomial.X)) (masudaPolynomial_bilinear_46_fourth m n (2-r))
  rw [show 2-r-2=-r by ring,show 2-r+1=-(r-3) by ring,show 2-r=-(r-2) by ring,show -(r-2)-1=-(r-1) by ring] at h
  simp only [Polynomial.sub_comp,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_comp,masudaPolynomial_neg_comp] at h
  have hc2 : Polynomial.C (-(r-2)-(m:ℂ)-(n:ℂ)-3)=-(Polynomial.C (r+(m:ℂ)+(n:ℂ)+1)) := by
    rw [←map_neg]; congr 1; ring
  rw [hc2] at h
  apply mul_left_cancel₀ (mul_ne_zero (masudaS_ne (m+1) n) (masudaS_ne (m+1) (n+1)))
  have hs:=masudaS_switch2 n m
  rw [masudaS_symm (n+1) (m+2),masudaS_symm n m,masudaS_symm n (m+1),masudaS_symm (n+1) (m+1)] at hs
  linear_combination -h-hs*Polynomial.C (2*(m:ℂ)+3)*masudaPolynomial (m+2) (n+1) (r-1)*masudaPolynomial m n (r-2)

end
end LaguerreDiscriminant
