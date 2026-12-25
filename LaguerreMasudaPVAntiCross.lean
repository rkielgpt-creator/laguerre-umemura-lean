module
public import LaguerreMasudaPVCross
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section
set_option maxHeartbeats 1000000

theorem masudaS_derivative (m n : ℕ) : (masudaS m n).derivative=0 := by
  simp [masudaS]

theorem masudaNegComp_deriv (m n : ℕ) (r : ℂ) :
    ((Rm m n (-r)).derivative).comp (-Polynomial.X)=
      -masudaS m n*(Rm m n r).derivative := by
  have h:=congrArg Polynomial.derivative (masudaPolynomial_neg_comp m n r)
  rw [Polynomial.derivative_comp,Polynomial.derivative_neg,Polynomial.derivative_X,
    Polynomial.derivative_mul,masudaS_derivative,zero_mul,zero_add] at h
  linear_combination -h

theorem masudaNegComp_deriv2 (m n : ℕ) (r : ℂ) :
    ((Rm m n (-r)).derivative.derivative).comp (-Polynomial.X)=
      masudaS m n*(Rm m n r).derivative.derivative := by
  have h:=congrArg Polynomial.derivative (masudaNegComp_deriv m n r)
  rw [Polynomial.derivative_comp,Polynomial.derivative_neg,Polynomial.derivative_X,
    Polynomial.derivative_mul,Polynomial.derivative_neg,masudaS_derivative,neg_zero,zero_mul,zero_add] at h
  linear_combination -h

theorem masudaS_vertical_all (m n : ℕ) :
    masudaS m (n+1)*masudaS m (n-1)=-(masudaS m n)^2 := by
  cases n with
  | zero =>
    norm_num
    rw [masudaS_one_right]
    ring
  | succ n =>
    change masudaS m (n+2)*masudaS m n=-(masudaS m (n+1))^2
    rw [masudaS_symm m (n+2),masudaS_symm m n,masudaS_symm m (n+1)]
    exact masudaS_neighbor_horizontal n m

/-- The other vertical Toda identity, obtained by simultaneous argument and
parameter reflection, including the actual zero-index boundary. -/
theorem masudaVertical_reflected (m n : ℕ) (r : ℂ) :
    let f := Rm m n r
    2*Polynomial.X*(f.derivative.derivative*f-f.derivative^2)+2*f.derivative*f+
    (Polynomial.C (1/4:ℂ)*Polynomial.X-Polynomial.C ((r-2*(n:ℂ)-1)/2))*f^2+
    Polynomial.C ((2*(n:ℂ)+1)/2)*Rm m (n+1) (r-1)*masudaLowerV m n (r+1)=0 := by
  have h:=congrArg (fun p : ℂ[X]=>p.comp (-Polynomial.X)) (masudaVertical_all m n (-r))
  unfold masudaLowerV at h ⊢
  rw [show -r+1=-(r-1) by ring,show -r-1=-(r+1) by ring] at h
  simp only [Polynomial.add_comp,Polynomial.sub_comp,Polynomial.mul_comp,Polynomial.pow_comp,
    Polynomial.C_comp,Polynomial.X_comp,Polynomial.zero_comp,Polynomial.ofNat_comp,
    masudaNegComp_deriv2,masudaNegComp_deriv,masudaPolynomial_neg_comp] at h
  have hC : Polynomial.C ((-r+2*(n:ℂ)+1)/2)=
      -Polynomial.C ((r-2*(n:ℂ)-1)/2) := by rw [←map_neg];congr 1;ring
  rw [hC,sub_neg_eq_add] at h
  let f:=Rm m n r
  let S:=masudaS m n
  let A:=Rm m (n+1) (r-1)
  let B:=Rm m (n-1) (r+1)
  let b:=Polynomial.C ((2*(n:ℂ)+1)/2)
  change 2*(-Polynomial.X)*((S*f.derivative.derivative)*(S*f)-(-S*f.derivative)^2)+
    2*(-S*f.derivative)*(S*f)+
    (Polynomial.C (1/4:ℂ)*(-Polynomial.X)+Polynomial.C ((r-2*(n:ℂ)-1)/2))*(S*f)^2+
    b*(masudaS m (n+1)*A)*(masudaS m (n-1)*B)=0 at h
  have hs := masudaS_vertical_all m n
  change masudaS m (n+1)*masudaS m (n-1)=-S^2 at hs
  change 2*Polynomial.X*(f.derivative.derivative*f-f.derivative^2)+2*f.derivative*f+
    (Polynomial.C (1/4:ℂ)*Polynomial.X-Polynomial.C ((r-2*(n:ℂ)-1)/2))*f^2+b*A*B=0
  apply mul_left_cancel₀ (pow_ne_zero 2 (masudaS_ne m n))
  rw [mul_zero]
  linear_combination -h+b*A*B*hs

theorem masuda417_all (m n : ℕ) (r : ℂ) :
    (Polynomial.C (1/2:ℂ)*Polynomial.X)*Rm (m+1) n (r+2)*Rm m n (r-1) =
      Polynomial.C (-(2*(n:ℂ)+1))*Rm m (n+1) r*masudaLowerV (m+1) n (r+1)+
      Polynomial.C (r+(m:ℂ)-(n:ℂ)+1)*Rm m n (r+1)*Rm (m+1) n r := by
  cases n with
  | zero =>
    simpa [masudaLowerV] using masudaPolynomial_bilinear_417_pure_top m r
  | succ n =>
    push_cast
    dsimp [masudaLowerV]
    rw [show -(2*((n:ℂ)+1)+1)=-(2*(n:ℂ)+3) by ring,
      show r+(m:ℂ)-((n:ℂ)+1)+1=r+(m:ℂ)-(n:ℂ) by ring]
    exact masudaPolynomial_bilinear_417 m n r

theorem masudaAnti_cross (m n : ℕ) (r : ℂ) :
    let F := Rm (m+1) n r
    let H := Rm m (n+1) r
    Polynomial.X*(Rm (m+1) n (r-2)*Rm m (n+1) (r+2)-
      Rm (m+1) n (r+2)*Rm m (n+1) (r-2)) =
      8*Polynomial.C (-((m:ℂ)+(n:ℂ)+2))*F*H+16*Polynomial.C r*masudaW F H := by
  let F:=Rm (m+1) n r
  let H:=Rm m (n+1) r
  let Ap:=Rm (m+1) (n+1) (r+1)
  let Am:=Rm (m+1) (n+1) (r-1)
  let Bp:=Rm m n (r+1)
  let Bm:=Rm m n (r-1)
  let Fp:=Rm (m+1) n (r+2)
  let Fm:=Rm (m+1) n (r-2)
  let Hp:=Rm m (n+1) (r+2)
  let Hm:=Rm m (n+1) (r-2)
  let D:=Rm (m+2) n (r-1)
  let E:=masudaLowerV (m+1) n (r+1)
  let b:ℂ[X]:=Polynomial.C ((2*(m:ℂ)+3)/2)
  let c:ℂ[X]:=Polynomial.C ((2*(n:ℂ)+1)/2)
  let M:ℂ[X]:=Polynomial.C (r-(m:ℂ)-(n:ℂ)-2)
  let W:=masudaW F H
  have h1:=masudaTodaH_zero m n r
  change 2*Polynomial.X*(F.derivative.derivative*F-F.derivative^2)+2*F.derivative*F+
    (Polynomial.C (1/4:ℂ)*Polynomial.X+Polynomial.C ((r-2*(m:ℂ)-3)/2))*F^2-b*D*Bp=0 at h1
  have h2:=masudaVertical_reflected (m+1) n r
  change 2*Polynomial.X*(F.derivative.derivative*F-F.derivative^2)+2*F.derivative*F+
    (Polynomial.C (1/4:ℂ)*Polynomial.X-Polynomial.C ((r-2*(n:ℂ)-1)/2))*F^2+c*Am*E=0 at h2
  have hcDiff : Polynomial.C ((r-2*(m:ℂ)-3)/2)+Polynomial.C ((r-2*(n:ℂ)-1)/2)=M := by
    dsimp [M]; rw [←map_add]; congr 1; ring
  have hT : M*F^2-b*D*Bp-c*E*Am=0 := by
    linear_combination h1-h2-F^2*hcDiff
  have hA := masudaPolynomial_bilinear_46_seventh m n (r+1)
  rw [show r+1-3=r-2 by ring,show r+1-2=r-1 by ring,show r+1-1=r by ring,
      show r+1-(m:ℂ)+(n:ℂ)-2=r-(m:ℂ)+(n:ℂ)-1 by ring] at hA
  have hB := masuda417_all m n r
  change Polynomial.C (1/2:ℂ)*Polynomial.X*Ap*Fm =
    Polynomial.C (2*(m:ℂ)+3)*D*H-Polynomial.C (r-(m:ℂ)+(n:ℂ)-1)*F*Am at hA
  change Polynomial.C (1/2:ℂ)*Polynomial.X*Fp*Bm =
    Polynomial.C (-(2*(n:ℂ)+1))*H*E+Polynomial.C (r+(m:ℂ)-(n:ℂ)+1)*Bp*F at hB
  have hb : 2*b=Polynomial.C (2*(m:ℂ)+3) := by
    dsimp [b]; rw [←Polynomial.C_ofNat,←map_mul]; congr 1;ring
  have hc : -2*c=Polynomial.C (-(2*(n:ℂ)+1)) := by
    dsimp [c]; rw [←Polynomial.C_ofNat,←map_neg,←map_mul]; congr 1;ring
  rw [←hb] at hA
  rw [←hc] at hB
  have hhalf : 2*Polynomial.C (1/2:ℂ)=(1:ℂ[X]) := by
    rw [←Polynomial.C_ofNat,←map_mul]; norm_num
  have hCoeff : Polynomial.C (r-(m:ℂ)+(n:ℂ)-1)+Polynomial.C (r+(m:ℂ)-(n:ℂ)+1)=2*Polynomial.C r := by
    rw [←map_add,←Polynomial.C_ofNat,←map_mul]; congr 1;ring
  have h10p : 2*Ap*Bp=Fp*H+F*Hp := by
    have h:=masudaPolynomial_product_10b m n (r+1)
    rw [show r+1-1=r by ring,show r+1+1=r+2 by ring] at h
    change 2*Ap*Bp=F*Hp+Fp*H at h
    linear_combination h
  have h10m : 2*Am*Bm=Fm*H+F*Hm := by
    have h:=masudaPolynomial_product_10b m n (r-1)
    rw [show r-1-1=r-2 by ring,show r-1+1=r by ring] at h
    exact h
  have hComb : Polynomial.X*F*(Fm*Hp-Fp*Hm)-8*M*F^2*H+
      8*Polynomial.C r*Am*Bp*F=0 := by
    linear_combination 4*Bp*hA-4*Am*hB-8*H*hT-4*Am*Bp*F*hCoeff-
      Polynomial.X*Fm*h10p+Polynomial.X*Fp*h10m-
      2*Polynomial.X*(Fm*Ap*Bp-Fp*Am*Bm)*hhalf
  have hG : 2*F*H=Ap*Bm+Am*Bp := by
    have h:=masudaPolynomial_product_10a m n r
    change 2*F*H=Am*Bp+Ap*Bm at h
    linear_combination h
  have hW : 4*W=Ap*Bm-Am*Bp := masudaPolynomial_hirota_9a m n r
  have hQ : Am*Bp-F*H+2*W=0 := by
    apply mul_left_cancel₀ (show (2:ℂ[X])≠0 by norm_num)
    linear_combination -hG+hW
  have hM : M-Polynomial.C r-Polynomial.C (-((m:ℂ)+(n:ℂ)+2))=0 := by
    dsimp [M]
    rw [←map_sub,←map_sub]
    simp
    ring
  change Polynomial.X*(Fm*Hp-Fp*Hm)=8*Polynomial.C (-((m:ℂ)+(n:ℂ)+2))*F*H+16*Polynomial.C r*W
  apply mul_left_cancel₀ (masudaPolynomial_ne (m+1) n r)
  linear_combination hComb+8*F^2*H*hM-8*Polynomial.C r*F*hQ
end
end LaguerreDiscriminant
