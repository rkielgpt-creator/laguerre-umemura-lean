module
public import LaguerreMasudaDifferential
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

abbrev Rm := masudaPolynomial
def masudaW (p q : ℂ[X]) : ℂ[X] := p.derivative*q-p*q.derivative

theorem masuda_hirota_ratio_derivative (m n : ℕ) (r : ℂ) :
   16*((masudaW (Rm (m+1) (n+1) r) (Rm m n r)).derivative*
      (Rm (m+1) (n+1) r*Rm m n r)-
      masudaW (Rm (m+1) (n+1) r) (Rm m n r)*(Rm (m+1) (n+1) r*Rm m n r).derivative)=
    Rm (m+1) (n+1) (r+2)*Rm (m+1) (n+1) (r-2)*(Rm m n r)^2-
    (Rm (m+1) (n+1) r)^2*Rm m n (r+2)*Rm m n (r-2) := by
  let F:=Rm (m+1) (n+1) r
  let H:=Rm m n r
  let Aplus:=Rm (m+1) n (r+1)
  let Aminus:=Rm (m+1) n (r-1)
  let Bplus:=Rm m (n+1) (r+1)
  let Bminus:=Rm m (n+1) (r-1)
  let Fplus:=Rm (m+1) (n+1) (r+2)
  let Fminus:=Rm (m+1) (n+1) (r-2)
  let Hplus:=Rm m n (r+2)
  let Hminus:=Rm m n (r-2)
  let P:=Aplus*Bminus
  let Q:=Aminus*Bplus
  let W:=masudaW F H
  let G:=F*H
  have hW : 4*W=P-Q := masudaPolynomial_hirota_9b m n r
  have hG : 2*G=P+Q := by
    dsimp [G,P,Q,F,H,Aplus,Aminus,Bplus,Bminus]
    have h:=masudaPolynomial_product_10b m n r
    linear_combination h
  have hWd : 4*W.derivative=P.derivative-Q.derivative := by
    have h:=congrArg Polynomial.derivative hW
    simpa using h
  have hGd : 2*G.derivative=P.derivative+Q.derivative := by
    have h:=congrArg Polynomial.derivative hG
    simpa using h
  have hc : (2:ℂ[X])≠0 := by norm_num
  have hratio : 4*(W.derivative*G-W*G.derivative)=P.derivative*Q-P*Q.derivative := by
    apply mul_left_cancel₀ hc
    linear_combination 2*G*hWd+(P.derivative-Q.derivative)*hG-2*G.derivative*hW-(P-Q)*hGd
  have h9p : 4*masudaW Aplus Bplus=Fplus*H-F*Hplus := by
    dsimp [masudaW,Aplus,Bplus,Fplus,H,F,Hplus]
    have h:=masudaPolynomial_hirota_9a m n (r+1)
    rw [show r+1+1=r+2 by ring,show r+1-1=r by ring] at h
    exact h
  have h9m : 4*masudaW Aminus Bminus=F*Hminus-Fminus*H := by
    dsimp [masudaW,Aminus,Bminus,Fminus,H,F,Hminus]
    have h:=masudaPolynomial_hirota_9a m n (r-1)
    rw [show r-1+1=r by ring,show r-1-1=r-2 by ring] at h
    exact h
  have h10p : 2*Aplus*Bplus=F*Hplus+Fplus*H := by
    dsimp [Aplus,Bplus,Fplus,H,F,Hplus]
    have h:=masudaPolynomial_product_10a m n (r+1)
    rw [show r+1+1=r+2 by ring,show r+1-1=r by ring] at h
    exact h
  have h10m : 2*Aminus*Bminus=Fminus*H+F*Hminus := by
    dsimp [Aminus,Bminus,Fminus,H,F,Hminus]
    have h:=masudaPolynomial_product_10a m n (r-1)
    rw [show r-1+1=r by ring,show r-1-1=r-2 by ring] at h
    exact h
  have hcross : 4*(P.derivative*Q-P*Q.derivative) =
      (Fplus*H-F*Hplus)*Aminus*Bminus-(F*Hminus-Fminus*H)*Aplus*Bplus := by
    dsimp [P,Q]
    simp only [Polynomial.derivative_mul]
    unfold masudaW at h9p h9m
    linear_combination Aminus*Bminus*h9p-Aplus*Bplus*h9m
  have hprod : 4*(P.derivative*Q-P*Q.derivative)=Fplus*Fminus*H^2-F^2*Hplus*Hminus := by
    apply mul_left_cancel₀ hc
    linear_combination 2*hcross+(Fplus*H-F*Hplus)*h10m-(F*Hminus-Fminus*H)*h10p
  change 16*(W.derivative*G-W*G.derivative)=Fplus*Fminus*H^2-F^2*Hplus*Hminus
  linear_combination 4*hratio+hprod

/-- The first raw Toda residual at actual horizontal index m+1. -/
def masudaTodaH (m n : ℕ) (r : ℂ) : ℂ[X] :=
  let f := Rm (m+1) n r
  2*Polynomial.X*(f.derivative.derivative*f-f.derivative^2)+2*f.derivative*f+
    (Polynomial.C (1/4:ℂ)*Polynomial.X+Polynomial.C ((r-2*(m:ℂ)-3)/2))*f^2-
    Polynomial.C ((2*(m:ℂ)+3)/2)*Rm (m+2) n (r-1)*Rm m n (r+1)

/-- Down-diagonal propagation of the first Toda equation in the entire
positive interior. The lower cell is not assumed proved in this identity. -/
theorem masudaTodaH_recurrence (m n : ℕ) (r : ℂ) :
    (Rm (m+1) n r)^2*masudaTodaH (m+1) (n+1) r =
      (Rm (m+2) (n+1) r)^2*masudaTodaH m n r := by
  let F:=Rm (m+2) (n+1) r
  let H:=Rm (m+1) n r
  let Aplus:=Rm (m+2) n (r+1)
  let Aminus:=Rm (m+2) n (r-1)
  let Bplus:=Rm (m+1) (n+1) (r+1)
  let Bminus:=Rm (m+1) (n+1) (r-1)
  let Fplus:=Rm (m+2) (n+1) (r+2)
  let Fminus:=Rm (m+2) (n+1) (r-2)
  let Hplus:=Rm (m+1) n (r+2)
  let Hminus:=Rm (m+1) n (r-2)
  let Dminus:=Rm (m+3) (n+1) (r-1)
  let Eplus:=Rm m n (r+1)
  let P:=Aplus*Bminus
  let Q:=Aminus*Bplus
  let W:=masudaW F H
  let G:=F*H
  let Xh:=Polynomial.C (1/2:ℂ)*Polynomial.X
  let b : ℂ:=2*(m:ℂ)+5
  let b' : ℂ:=2*(m:ℂ)+3
  let c : ℂ:=r-(m:ℂ)-(n:ℂ)-4
  let c' : ℂ:=r-(m:ℂ)-(n:ℂ)-2
  let cf : ℂ:=(r-2*(m+1:ℕ)-3)/2
  let ch : ℂ:=(r-2*(m:ℂ)-3)/2
  have hW : 4*W=P-Q := masudaPolynomial_hirota_9b (m+1) n r
  have hG : 2*G=P+Q := by
    dsimp [G,P,Q,F,H,Aplus,Aminus,Bplus,Bminus]
    linear_combination masudaPolynomial_product_10b (m+1) n r
  have hr : 16*(W.derivative*G-W*G.derivative)=Fplus*Fminus*H^2-F^2*Hplus*Hminus :=
    masuda_hirota_ratio_derivative (m+1) n r
  have h10p : 2*Aplus*Bplus=F*Hplus+Fplus*H := by
    dsimp [Aplus,Bplus,Fplus,H,F,Hplus]
    have h:=masudaPolynomial_product_10a (m+1) n (r+1)
    rw [show r+1+1=r+2 by ring,show r+1-1=r by ring] at h
    exact h
  have h10m : 2*Aminus*Bminus=Fminus*H+F*Hminus := by
    dsimp [Aminus,Bminus,Fminus,H,F,Hminus]
    have h:=masudaPolynomial_product_10a (m+1) n (r-1)
    rw [show r-1+1=r by ring,show r-1-1=r-2 by ring] at h
    exact h
  have h4 : Xh*Fminus*Aplus=Polynomial.C b*Dminus*H-Polynomial.C c*Aminus*F := by
    dsimp [Xh,Fminus,Aplus,b,Dminus,H,c,Aminus,F]
    have h:=masudaPolynomial_bilinear_46_fourth (m+1) n r
    push_cast at h
    rw [show 2*((m:ℂ)+1)+3=2*m+5 by ring,show r-((m:ℂ)+1)-n-3=r-m-n-4 by ring] at h
    exact h
  have hB : Xh*Bminus*Hplus=Polynomial.C b'*F*Eplus-Polynomial.C c'*H*Bplus := by
    dsimp [Xh,Bminus,Hplus,b',F,Eplus,c',H,Bplus]
    have h:=masudaPolynomial_bilinear_46_fourth m n (r+1)
    rw [show r+1-2=r-1 by ring,show r+1+1=r+2 by ring,show r+1-1=r by ring,
      show r+1-(m:ℂ)-(n:ℂ)-3=r-m-n-2 by ring] at h
    exact h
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
    rw [←map_sub,show cf-ch= -1 by dsimp [cf,ch];push_cast;ring]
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
  change H^2*masudaTodaH (m+1) (n+1) r=F^2*masudaTodaH m n r
  unfold masudaTodaH
  simp only
  rw [show (2*((m+1:ℕ):ℂ)+3)/2=b/2 by dsimp [b]; push_cast; ring]
  change H^2*(2*Polynomial.X*(F.derivative.derivative*F-F.derivative^2)+2*F.derivative*F+
    (Polynomial.C (1/4:ℂ)*Polynomial.X+Polynomial.C cf)*F^2-Polynomial.C (b/2)*Dminus*Bplus)=
    F^2*(2*Polynomial.X*(H.derivative.derivative*H-H.derivative^2)+2*H.derivative*H+
    (Polynomial.C (1/4:ℂ)*Polynomial.X+Polynomial.C ch)*H^2-Polynomial.C (b'/2)*Aminus*Eplus) 
  have h8 : (8:ℂ[X])≠0 := by norm_num
  apply mul_left_cancel₀ h8
  linear_combination Polynomial.X*(hr-hker)+16*hlin+8*F^2*H^2*hcF-ho+4*G*hW-4*G*hG

/-- The second raw Toda residual at actual vertical index n+1. -/
def masudaTodaV (m n : ℕ) (r : ℂ) : ℂ[X] :=
  let f := Rm m (n+1) r
  2*Polynomial.X*(f.derivative.derivative*f-f.derivative^2)+2*f.derivative*f+
    (Polynomial.C (1/4:ℂ)*Polynomial.X-Polynomial.C ((r+2*(n:ℂ)+3)/2))*f^2+
    Polynomial.C ((2*(n:ℂ)+3)/2)*Rm m (n+2) (r+1)*Rm m n (r-1)

theorem masudaS_neighbor_horizontal (m n : ℕ) :
    masudaS (m+2) n*masudaS m n=-(masudaS (m+1) n)^2 := by
  have h1:=masudaD_twice (m+2) n
  have h2:=masudaD_twice m n
  have h3:=masudaD_twice (m+1) n
  have he : masudaD (m+2) n+masudaD m n=2*masudaD (m+1) n+1 := by nlinarith
  unfold masudaS
  rw [←map_mul,←pow_add,he,pow_succ,show 2*masudaD (m+1) n=masudaD (m+1) n*2 by omega,pow_mul,
    mul_neg,mul_one,map_neg,map_pow]

theorem masudaTodaV_reflect (m n : ℕ) (r : ℂ) :
    masudaTodaH n m (-r)=(masudaS (n+1) m)^2*masudaTodaV m n r := by
  unfold masudaTodaH masudaTodaV
  dsimp only
  rw [show -r-1=-(r+1) by ring,show -r+1=-(r-1) by ring]
  simp only [masudaPolynomial_neg_param]
  simp only [masudaS,Polynomial.derivative_C_mul] -- derivatives see only scalar coefficients
  -- Retain the scalar signs as a single constant in the algebraic cancellation.
  have hs := masudaS_neighbor_horizontal n m
  unfold masudaS at hs
  have hcf : Polynomial.C ((-r-2*(n:ℂ)-3)/2)= -Polynomial.C ((r+2*(n:ℂ)+3)/2) := by
    rw [←map_neg]; congr 1; ring
  rw [hcf]
  linear_combination -hs*Polynomial.C ((2*(n:ℂ)+3)/2)*
    Rm m (n+2) (r+1)*Rm m n (r-1)

theorem masudaTodaV_recurrence (m n : ℕ) (r : ℂ) :
    (Rm m (n+1) r)^2*masudaTodaV (m+1) (n+1) r=
      (Rm (m+1) (n+2) r)^2*masudaTodaV m n r := by
  have h:=masudaTodaH_recurrence n m (-r)
  simp only [Rm,masudaPolynomial_neg_param,masudaTodaV_reflect] at h
  have hx : (masudaS (n+1) m)^2*(masudaS (n+2) (m+1))^2≠0 :=
    mul_ne_zero (pow_ne_zero _ (masudaS_ne _ _)) (pow_ne_zero _ (masudaS_ne _ _))
  apply mul_left_cancel₀ hx
  linear_combination h

end
end LaguerreDiscriminant
