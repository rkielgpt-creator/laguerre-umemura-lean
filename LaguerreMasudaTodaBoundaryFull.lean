module
public import LaguerreMasudaTodaAnti
public import LaguerreMasudaBoundary416
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

theorem masudaS_one_right (n : ℕ) : masudaS n 1= -masudaS n 0 := by
  have h1:=masudaD_twice n 1
  have h0:=masudaD_twice n 0
  have h : masudaD n 1=masudaD n 0+1 := by omega
  simp [masudaS,h,pow_succ]

theorem masudaS_one_left (n : ℕ) : masudaS 1 n= -masudaS 0 n := by
  rw [masudaS_symm 1 n,masudaS_symm 0 n,masudaS_one_right]

/-- Third relation of (4.6) at horizontal index zero, where the
published negative-index convention gives R[-1,n]=R[0,n]. -/
theorem masudaBoundaryThird (n : ℕ) (r : ℂ) :
    (Polynomial.C (1/2:ℂ)*Polynomial.X)*Rm 0 (n+1) (r-2)*Rm 0 n (r+1) =
      Rm 1 n r*Rm 0 (n+1) (r-1)-
      Polynomial.C (r-(n:ℂ)-1)*Rm 0 n (r-1)*Rm 0 (n+1) r := by
  have h:=masudaPolynomial_bilinear_417_pure_top n (-r)
  rw [show -r+2=-(r-2) by ring,show -r-1=-(r+1) by ring,show -r+1=-(r-1) by ring] at h
  simp only [masudaPolynomial_neg_param,masudaS_one_right] at h
  have hc : Polynomial.C (-r+(n:ℂ)+1)= -Polynomial.C (r-(n:ℂ)-1) := by
    rw [←map_neg];congr 1;ring
  rw [hc] at h
  apply mul_left_cancel₀ (mul_ne_zero (masudaS_ne (n+1) 0) (masudaS_ne n 0))
  linear_combination h

theorem masudaBoundarySeventh (n : ℕ) (r : ℂ) :
    (Polynomial.C (1/2:ℂ)*Polynomial.X)*Rm 0 (n+1) r*Rm 0 n (r-3) =
      Rm 1 n (r-2)*Rm 0 (n+1) (r-1)-
      Polynomial.C (r+(n:ℂ)-1)*Rm 0 n (r-1)*Rm 0 (n+1) (r-2) := by
  have h:=congrArg (fun p:ℂ[X]=>p.comp (-Polynomial.X)) (masudaBoundaryThird n (2-r))
  simp only [Rm] at h
  rw [show 2-r-2=-r by ring,show 2-r+1=-(r-3) by ring,
    show 2-r=-(r-2) by ring,show -(r-2)-1=-(r-1) by ring] at h
  simp only [Polynomial.sub_comp,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.X_comp,masudaPolynomial_neg_comp,masudaS_one_left] at h
  have hc : Polynomial.C (-(r-2)-(n:ℂ)-1)= -Polynomial.C (r+(n:ℂ)-1) := by
    rw [←map_neg];congr 1;ring
  rw [hc] at h
  apply mul_left_cancel₀ (mul_ne_zero (masudaS_ne 0 (n+1)) (masudaS_ne 0 n))
  linear_combination -h

/-- The first raw Toda residual at original horizontal index zero; the
negative neighbor is identified with R[0,n] by (4.4). -/
def masudaTodaH0 (n : ℕ) (r : ℂ) : ℂ[X] :=
  let f := Rm 0 n r
  2*Polynomial.X*(f.derivative.derivative*f-f.derivative^2)+2*f.derivative*f+
    (Polynomial.C (1/4:ℂ)*Polynomial.X+Polynomial.C ((r-1)/2))*f^2-
    Polynomial.C (1/2:ℂ)*Rm 1 n (r-1)*Rm 0 n (r+1)
theorem masudaTodaH_boundary_anti (n : ℕ) (r : ℂ) :
    (Rm 0 (n+1) r)^2*masudaTodaH 0 n r =
      (Rm 1 n r)^2*masudaTodaH0 (n+1) r := by
  let F:=Rm 1 n r
  let H:=Rm 0 (n+1) r
  let Aplus:=Rm 1 (n+1) (r+1)
  let Aminus:=Rm 1 (n+1) (r-1)
  let Bplus:=Rm 0 n (r+1)
  let Bminus:=Rm 0 n (r-1)
  let Fplus:=Rm 1 n (r+2)
  let Fminus:=Rm 1 n (r-2)
  let Hplus:=Rm 0 (n+1) (r+2)
  let Hminus:=Rm 0 (n+1) (r-2)
  let Dminus:=Rm 2 n (r-1)
  let Eplus:=Rm 0 (n+1) (r+1)
  let P:=Aplus*Bminus
  let Q:=Aminus*Bplus
  let W:=masudaW F H
  let G:=F*H
  let Xh:=Polynomial.C (1/2:ℂ)*Polynomial.X
  let b : ℂ:=3
  let b' : ℂ:=1
  let c : ℂ:=r+(n:ℂ)-1
  let c' : ℂ:=r+(n:ℂ)+1
  let cf : ℂ:=(r-3)/2
  let ch : ℂ:=(r-1)/2
  have hW : 4*W=P-Q := masudaPolynomial_hirota_9a 0 n r
  have hG : 2*G=P+Q := by
    dsimp [G,P,Q,F,H,Aplus,Aminus,Bplus,Bminus]
    linear_combination masudaPolynomial_product_10a 0 n r
  have hr : 16*(W.derivative*G-W*G.derivative)=Fplus*Fminus*H^2-F^2*Hplus*Hminus :=
    masuda_hirota_ratio_derivative_anti 0 n r
  have h10p : 2*Aplus*Bplus=F*Hplus+Fplus*H := by
    dsimp [Aplus,Bplus,Fplus,H,F,Hplus]
    have h:=masudaPolynomial_product_10b 0 n (r+1)
    rw [show r+1+1=r+2 by ring,show r+1-1=r by ring] at h
    exact h
  have h10m : 2*Aminus*Bminus=Fminus*H+F*Hminus := by
    dsimp [Aminus,Bminus,Fminus,H,F,Hminus]
    have h:=masudaPolynomial_product_10b 0 n (r-1)
    rw [show r-1+1=r by ring,show r-1-1=r-2 by ring] at h
    exact h
  have h4 : Xh*Fminus*Aplus=Polynomial.C b*Dminus*H-Polynomial.C c*Aminus*F := by
    dsimp [Xh,Fminus,Aplus,b,Dminus,H,c,Aminus,F]
    have h:=masudaPolynomial_bilinear_46_seventh 0 n (r+1)
    norm_num only [Nat.cast_zero,mul_zero,add_zero,sub_zero] at h
    rw [show r+1-3=r-2 by ring,show r+1-2=r-1 by ring,
      show r+1-1=r by ring,show r+1+(n:ℂ)-2=r+n-1 by ring] at h
    linear_combination h
  have hB : Xh*Bminus*Hplus=Polynomial.C b'*F*Eplus-Polynomial.C c'*H*Bplus := by
    dsimp [Xh,Bminus,Hplus,b',F,Eplus,c',H,Bplus]
    have h:=masudaBoundarySeventh n (r+2)
    rw [show r+2-2=r by ring,show r+2-1=r+1 by ring,
      show r+2-3=r-1 by ring,show r+2+↑n-1=r+↑n+1 by ring] at h
    simp only [Polynomial.C_1]
    linear_combination h
  have hcB : (2:ℂ[X])*Polynomial.C (b/2)=Polynomial.C b := by
    rw [←map_ofNat Polynomial.C,←map_mul]
    congr 1
    ring
  have hcB' : (2:ℂ[X])*Polynomial.C (b'/2)=Polynomial.C b' := by
    rw [←map_ofNat Polynomial.C,←map_mul]
    congr 1
    ring
  have hcX : 2*Xh=Polynomial.X := by
    dsimp [Xh]
    rw [←mul_assoc,←map_ofNat Polynomial.C,←map_mul]
    norm_num
  have hcC : Polynomial.C c'-Polynomial.C c=2 := by
    rw [←map_sub,show c'-c=2 by dsimp [c',c];ring]
    norm_num [map_ofNat]
  have hcF : Polynomial.C cf-Polynomial.C ch= -1 := by
    rw [←map_sub,show cf-ch= -1 by dsimp [cf,ch];ring]
    simp
  have ho : 8*(H^2*Polynomial.C (b/2)*Dminus*Bplus-F^2*Polynomial.C (b'/2)*Aminus*Eplus)=
      Polynomial.X*(Fplus*Fminus*H^2-F^2*Hplus*Hminus)-8*Q*G := by
    dsimp [Q,G]
    linear_combination -4*H*Bplus*h4+4*F*Aminus*hB+
      2*Xh*Fminus*H*h10p-2*Xh*F*Hplus*h10m+
      4*H^2*Dminus*Bplus*hcB-4*F^2*Aminus*Eplus*hcB'+
      hcX*(Fplus*Fminus*H^2-F^2*Hplus*Hminus)-4*hcC*Aminus*Bplus*F*H
  have hker : 16*(W.derivative*G-W*G.derivative)=
      16*(H^2*(F.derivative.derivative*F-F.derivative^2)-F^2*(H.derivative.derivative*H-H.derivative^2)) := by
    simp [W,G,masudaW,Polynomial.derivative_sub,Polynomial.derivative_mul]
    ring
  have hlin : H^2*F.derivative*F-F^2*H.derivative*H=W*G := by
    dsimp [W,G,masudaW]
    ring
  change H^2*masudaTodaH 0 n r=F^2*masudaTodaH0 (n+1) r
  unfold masudaTodaH masudaTodaH0
  dsimp only
  norm_num only [Nat.cast_zero,mul_zero,add_zero,sub_zero]
  change H^2*(2*Polynomial.X*(F.derivative.derivative*F-F.derivative^2)+2*F.derivative*F+
    (Polynomial.C (1/4:ℂ)*Polynomial.X+Polynomial.C cf)*F^2-Polynomial.C (b/2)*Dminus*Bplus)=
    F^2*(2*Polynomial.X*(H.derivative.derivative*H-H.derivative^2)+2*H.derivative*H+
    (Polynomial.C (1/4:ℂ)*Polynomial.X+Polynomial.C ch)*H^2-Polynomial.C (b'/2)*Aminus*Eplus) 
  have h8 : (8:ℂ[X])≠0 := by norm_num
  apply mul_left_cancel₀ h8
  linear_combination Polynomial.X*(hr-hker)+16*hlin+8*F^2*H^2*hcF-ho+4*G*hW-4*G*hG

theorem masudaTodaH0_base (r : ℂ) : masudaTodaH0 0 r=0 := by
  unfold masudaTodaH0
  dsimp
  simp only [Rm,masudaPolynomial_00,masudaPolynomial_10]
  apply Polynomial.funext
  intro z
  simp [Polynomial.derivative_C,Polynomial.derivative_one]
  ring

theorem masudaTodaH0_zero (n : ℕ) (r : ℂ) : masudaTodaH0 n r=0 := by
  cases n with
  | zero=>exact masudaTodaH0_base r
  | succ n=>
    have h:=masudaTodaH_boundary_anti n r
    rw [masudaTodaH_zero,mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (pow_ne_zero _ (masudaPolynomial_ne 1 n r))

/-- Vertical boundary by the exact Masuda parameter reflection. -/
def masudaTodaV0 (m : ℕ) (r : ℂ) : ℂ[X] :=
  let f := Rm m 0 r
  2*Polynomial.X*(f.derivative.derivative*f-f.derivative^2)+2*f.derivative*f+
    (Polynomial.C (1/4:ℂ)*Polynomial.X-Polynomial.C ((r+1)/2))*f^2+
    Polynomial.C (1/2:ℂ)*Rm m 1 (r+1)*Rm m 0 (r-1)

theorem masudaTodaV0_zero (m : ℕ) (r : ℂ) : masudaTodaV0 m r=0 := by
  have h:=masudaTodaH0_zero m (-r)
  unfold masudaTodaH0 Rm at h
  dsimp only at h
  rw [show -r-1=-(r+1) by ring,show -r+1=-(r-1) by ring] at h
  simp only [masudaPolynomial_neg_param,masudaS_one_left] at h
  have hc : Polynomial.C (-(r+1)/2)= -Polynomial.C ((r+1)/2) := by
    rw [←map_neg];congr 1;ring
  -- Normalize the reflected scalar sign before cancelling.
  rw [hc] at h
  simp only [masudaS,Polynomial.derivative_C_mul] at h
  unfold masudaTodaV0 Rm
  dsimp only
  apply mul_left_cancel₀ (pow_ne_zero 2 (masudaS_ne 0 m))
  unfold masudaS
  linear_combination h

end
end LaguerreDiscriminant
