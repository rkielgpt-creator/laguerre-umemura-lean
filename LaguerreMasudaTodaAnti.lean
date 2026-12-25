module
public import LaguerreMasudaTodaRecurrence
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

/-- Anti-diagonal ratio derivative, by the same exact polynomial
elimination with the two unit-square identities exchanged. -/
theorem masuda_hirota_ratio_derivative_anti (m n : ℕ) (r : ℂ) :
   16*((masudaW (Rm (m+1) n r) (Rm m (n+1) r)).derivative*
      (Rm (m+1) n r*Rm m (n+1) r)-
      masudaW (Rm (m+1) n r) (Rm m (n+1) r)*(Rm (m+1) n r*Rm m (n+1) r).derivative)=
    Rm (m+1) n (r+2)*Rm (m+1) n (r-2)*(Rm m (n+1) r)^2-
    (Rm (m+1) n r)^2*Rm m (n+1) (r+2)*Rm m (n+1) (r-2) := by
  let F:=Rm (m+1) n r
  let H:=Rm m (n+1) r
  let Aplus:=Rm (m+1) (n+1) (r+1)
  let Aminus:=Rm (m+1) (n+1) (r-1)
  let Bplus:=Rm m n (r+1)
  let Bminus:=Rm m n (r-1)
  let Fplus:=Rm (m+1) n (r+2)
  let Fminus:=Rm (m+1) n (r-2)
  let Hplus:=Rm m (n+1) (r+2)
  let Hminus:=Rm m (n+1) (r-2)
  let P:=Aplus*Bminus
  let Q:=Aminus*Bplus
  let W:=masudaW F H
  let G:=F*H
  have hW : 4*W=P-Q := masudaPolynomial_hirota_9a m n r
  have hG : 2*G=P+Q := by
    dsimp [G,P,Q,F,H,Aplus,Aminus,Bplus,Bminus]
    have h:=masudaPolynomial_product_10a m n r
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
    have h:=masudaPolynomial_hirota_9b m n (r+1)
    rw [show r+1+1=r+2 by ring,show r+1-1=r by ring] at h
    exact h
  have h9m : 4*masudaW Aminus Bminus=F*Hminus-Fminus*H := by
    dsimp [masudaW,Aminus,Bminus,Fminus,H,F,Hminus]
    have h:=masudaPolynomial_hirota_9b m n (r-1)
    rw [show r-1+1=r by ring,show r-1-1=r-2 by ring] at h
    exact h
  have h10p : 2*Aplus*Bplus=F*Hplus+Fplus*H := by
    dsimp [Aplus,Bplus,Fplus,H,F,Hplus]
    have h:=masudaPolynomial_product_10b m n (r+1)
    rw [show r+1+1=r+2 by ring,show r+1-1=r by ring] at h
    exact h
  have h10m : 2*Aminus*Bminus=Fminus*H+F*Hminus := by
    dsimp [Aminus,Bminus,Fminus,H,F,Hminus]
    have h:=masudaPolynomial_product_10b m n (r-1)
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

/-- Anti-diagonal propagation of the horizontal Toda residual. -/
theorem masudaTodaH_anti_recurrence (m n : ℕ) (r : ℂ) :
    (Rm (m+1) (n+1) r)^2*masudaTodaH (m+1) n r =
      (Rm (m+2) n r)^2*masudaTodaH m (n+1) r := by
  let F:=Rm (m+2) n r
  let H:=Rm (m+1) (n+1) r
  let Aplus:=Rm (m+2) (n+1) (r+1)
  let Aminus:=Rm (m+2) (n+1) (r-1)
  let Bplus:=Rm (m+1) n (r+1)
  let Bminus:=Rm (m+1) n (r-1)
  let Fplus:=Rm (m+2) n (r+2)
  let Fminus:=Rm (m+2) n (r-2)
  let Hplus:=Rm (m+1) (n+1) (r+2)
  let Hminus:=Rm (m+1) (n+1) (r-2)
  let Dminus:=Rm (m+3) n (r-1)
  let Eplus:=Rm m (n+1) (r+1)
  let P:=Aplus*Bminus
  let Q:=Aminus*Bplus
  let W:=masudaW F H
  let G:=F*H
  let Xh:=Polynomial.C (1/2:ℂ)*Polynomial.X
  let b : ℂ:=2*(m:ℂ)+5
  let b' : ℂ:=2*(m:ℂ)+3
  let c : ℂ:=r-(m:ℂ)+(n:ℂ)-2
  let c' : ℂ:=r-(m:ℂ)+(n:ℂ)
  let cf : ℂ:=(r-2*(m+1:ℕ)-3)/2
  let ch : ℂ:=(r-2*(m:ℂ)-3)/2
  have hW : 4*W=P-Q := masudaPolynomial_hirota_9a (m+1) n r
  have hG : 2*G=P+Q := by
    dsimp [G,P,Q,F,H,Aplus,Aminus,Bplus,Bminus]
    linear_combination masudaPolynomial_product_10a (m+1) n r
  have hr : 16*(W.derivative*G-W*G.derivative)=Fplus*Fminus*H^2-F^2*Hplus*Hminus :=
    masuda_hirota_ratio_derivative_anti (m+1) n r
  have h10p : 2*Aplus*Bplus=F*Hplus+Fplus*H := by
    dsimp [Aplus,Bplus,Fplus,H,F,Hplus]
    have h:=masudaPolynomial_product_10b (m+1) n (r+1)
    rw [show r+1+1=r+2 by ring,show r+1-1=r by ring] at h
    exact h
  have h10m : 2*Aminus*Bminus=Fminus*H+F*Hminus := by
    dsimp [Aminus,Bminus,Fminus,H,F,Hminus]
    have h:=masudaPolynomial_product_10b (m+1) n (r-1)
    rw [show r-1+1=r by ring,show r-1-1=r-2 by ring] at h
    exact h
  have h4 : Xh*Fminus*Aplus=Polynomial.C b*Dminus*H-Polynomial.C c*Aminus*F := by
    dsimp [Xh,Fminus,Aplus,b,Dminus,H,c,Aminus,F]
    have h:=masudaPolynomial_bilinear_46_seventh (m+1) n (r+1)
    push_cast at h
    rw [show r+1-3=r-2 by ring,show r+1-2=r-1 by ring,
      show r+1-1=r by ring,show 2*((m:ℂ)+1)+3=2*m+5 by ring,
      show r+1-((m:ℂ)+1)+n-2=r-m+n-2 by ring] at h
    linear_combination h
  have hB : Xh*Bminus*Hplus=Polynomial.C b'*F*Eplus-Polynomial.C c'*H*Bplus := by
    dsimp [Xh,Bminus,Hplus,b',F,Eplus,c',H,Bplus]
    have h:=masudaPolynomial_bilinear_46_seventh m n (r+2)
    rw [show r+2-2=r by ring,show r+2-1=r+1 by ring,show r+2-3=r-1 by ring,
      show r+2-(m:ℂ)+(n:ℂ)-2=r-m+n by ring] at h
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
  change H^2*masudaTodaH (m+1) n r=F^2*masudaTodaH m (n+1) r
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

theorem masudaPolynomial_20 (r : ℂ) :
    masudaPolynomial 2 0 r=Polynomial.C (r^3/3-r/3)+
      Polynomial.C (r^2/2-1/2)*Polynomial.X+
      Polynomial.C (r/4)*Polynomial.X^2+
      Polynomial.C (1/24:ℂ)*Polynomial.X^3 := by
  apply Polynomial.funext
  intro z
  rw [masudaPolynomial_eval,Matrix.det_fin_two]
  norm_num [masudaMatrix,signedLaguerre,laguerre,genBinom,Finset.sum_range_succ,Finset.prod_range_succ]
  ring

theorem masudaPolynomial_21 (r : ℂ) :
    masudaPolynomial 2 1 r=masudaPolynomial 2 0 r*masudaPolynomial 0 1 r-(masudaPolynomial 1 0 r)^2 := by
  apply Polynomial.funext
  intro z
  rw [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow]
  simp only [masudaPolynomial_eval]
  rw [Matrix.det_fin_three,Matrix.det_fin_two,Matrix.det_fin_one,Matrix.det_fin_one]
  norm_num [masudaMatrix,signedLaguerre,laguerre,genBinom,Finset.sum_range_succ,Finset.prod_range_succ]
  ring

theorem masudaTodaH_base00 (r : ℂ) : masudaTodaH 0 0 r=0 := by
  unfold masudaTodaH
  dsimp
  simp only [Rm]
  rw [masudaPolynomial_10,masudaPolynomial_20,masudaPolynomial_00]
  apply Polynomial.funext
  intro z
  simp [Polynomial.derivative_add,Polynomial.derivative_mul,Polynomial.derivative_C,
    Polynomial.derivative_X,Polynomial.derivative_pow]
  ring

theorem masudaTodaH_base01 (r : ℂ) : masudaTodaH 0 1 r=0 := by
  unfold masudaTodaH
  dsimp
  simp only [Rm]
  rw [masudaPolynomial_11,masudaPolynomial_21,masudaPolynomial_20,
    masudaPolynomial_01,masudaPolynomial_10,masudaPolynomial_01]
  apply Polynomial.funext
  intro z
  simp [Polynomial.derivative_add,Polynomial.derivative_sub,Polynomial.derivative_mul,
    Polynomial.derivative_C,Polynomial.derivative_X,Polynomial.derivative_pow]
  ring

theorem masudaTodaH_up (m n : ℕ) (r : ℂ) (h:masudaTodaH m n r=0) :
    masudaTodaH (m+1) (n+1) r=0 := by
  have e:=masudaTodaH_recurrence m n r
  rw [h,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (masudaPolynomial_ne (m+1) n r))

theorem masudaTodaH_up_right (m n : ℕ) (r : ℂ) (h:masudaTodaH m (n+1) r=0) :
    masudaTodaH (m+1) n r=0 := by
  have e:=masudaTodaH_anti_recurrence m n r
  rw [h,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (masudaPolynomial_ne (m+1) (n+1) r))

theorem masudaTodaH_up_left (m n : ℕ) (r : ℂ) (h:masudaTodaH (m+1) n r=0) :
    masudaTodaH m (n+1) r=0 := by
  have e:=masudaTodaH_anti_recurrence m n r
  rw [h,mul_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero _ (masudaPolynomial_ne (m+2) n r))

/-- The diagonal and anti-diagonal recurrences together reduce the
whole nonnegative index lattice to two explicit small cells, not to
infinite previously unverified boundary families. -/
theorem masudaTodaH_zero (m n : ℕ) (r : ℂ) : masudaTodaH m n r=0 := by
  cases m with
  | zero =>
    cases n with
    | zero => exact masudaTodaH_base00 r
    | succ n =>
      cases n with
      | zero => exact masudaTodaH_base01 r
      | succ n =>
        exact masudaTodaH_up_left 0 (n+1) r
          (masudaTodaH_up 0 n r (masudaTodaH_zero 0 n r))
  | succ m =>
    cases n with
    | zero =>
      cases m with
      | zero => exact masudaTodaH_up_right 0 0 r (masudaTodaH_base01 r)
      | succ m =>
        exact masudaTodaH_up_right (m+1) 0 r
          (masudaTodaH_up m 0 r (masudaTodaH_zero m 0 r))
    | succ n =>
      exact masudaTodaH_up m n r (masudaTodaH_zero m n r)
termination_by m+n
decreasing_by all_goals omega

theorem masudaTodaV_zero (m n : ℕ) (r : ℂ) : masudaTodaV m n r=0 := by
  have h:=masudaTodaH_zero n m (-r)
  rw [masudaTodaV_reflect] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (masudaS_ne (n+1) m))

end
end LaguerreDiscriminant
