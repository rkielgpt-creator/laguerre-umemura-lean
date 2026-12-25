module
public import LaguerreMasudaTodaBoundaryFull
public import LaguerreUmemuraTodaAlgebra
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section

def masudaLowerV (m n : ℕ) (r : ℂ) := Rm m (n-1) r

theorem masudaVertical_all (m n : ℕ) (r : ℂ) :
    let f := Rm m n r
    2*Polynomial.X*(f.derivative.derivative*f-f.derivative^2)+2*f.derivative*f+
    (Polynomial.C (1/4:ℂ)*Polynomial.X-Polynomial.C ((r+2*(n:ℂ)+1)/2))*f^2+
    Polynomial.C ((2*(n:ℂ)+1)/2)*Rm m (n+1) (r+1)*masudaLowerV m n (r-1)=0 := by
  cases n with
  | zero =>
    simpa [masudaLowerV,masudaTodaV0] using masudaTodaV0_zero m r
  | succ n =>
    dsimp [masudaLowerV]
    have h:=masudaTodaV_zero m n r
    unfold masudaTodaV at h
    push_cast
    have hc : r+2*((n:ℂ)+1)+1=r+2*(n:ℂ)+3 := by ring
    have hc2 : 2*((n:ℂ)+1)+1=2*(n:ℂ)+3 := by ring
    rw [hc,hc2]
    exact h

theorem masudaFirst_all (m n : ℕ) (r : ℂ) :
    (Polynomial.C (1/2:ℂ)*Polynomial.X)*Rm (m+1) n (r+2)*Rm m n (r-1) =
      Polynomial.C (-(2*(n:ℂ)+1))*Rm (m+1) (n+1) (r+1)*masudaLowerV m n r+
      Polynomial.C (r+(m:ℂ)+(n:ℂ)+2)*Rm m n (r+1)*Rm (m+1) n r := by
  cases n with
  | zero =>
    simpa [masudaLowerV] using masudaPolynomial_bilinear_46_pure_top_first m r
  | succ n =>
    push_cast
    dsimp [masudaLowerV]
    have hc : -(2*((n:ℂ)+1)+1)=-(2*(n:ℂ)+3) := by ring
    have hc2 : r+(m:ℂ)+((n:ℂ)+1)+2=r+(m:ℂ)+(n:ℂ)+3 := by ring
    rw [hc,hc2]
    exact masudaPolynomial_bilinear_46_first m n r

theorem masudaMixedToda_diagonal (m n : ℕ) (r : ℂ) :
    let F := Rm (m+1) (n+1) r
    let H := Rm m n r
    todaBilinear Polynomial.X (Polynomial.C ((m:ℂ)+(n:ℂ)+2))
      F F.derivative F.derivative.derivative H H.derivative H.derivative.derivative=0 := by
  let F:=Rm (m+1) (n+1) r
  let H:=Rm m n r
  let Ap:=Rm (m+1) n (r+1)
  let Am:=Rm (m+1) n (r-1)
  let Bp:=Rm m (n+1) (r+1)
  let Bm:=Rm m (n+1) (r-1)
  let Fm:=Rm (m+1) (n+1) (r-2)
  let Hm:=Rm m n (r-2)
  let D:=Rm (m+2) (n+1) (r-1)
  let E:=masudaLowerV m n (r-1)
  let b:ℂ[X]:=Polynomial.C ((2*(m:ℂ)+3)/2)
  let c:ℂ[X]:=Polynomial.C ((2*(n:ℂ)+1)/2)
  let M:ℂ[X]:=Polynomial.C ((m:ℂ)+1)
  let N:ℂ[X]:=Polynomial.C ((n:ℂ)+1)
  let S:ℂ[X]:=Polynomial.C (r/2)
  let W:=masudaW F H
  have h8raw:=masudaPolynomial_bilinear_46_fourth m n r
  change Polynomial.C (1/2:ℂ)*Polynomial.X*Fm*Ap =
    Polynomial.C (2*(m:ℂ)+3)*D*H-Polynomial.C (r-(m:ℂ)-(n:ℂ)-3)*Am*F at h8raw
  have h9raw:=masudaFirst_all m n (r-1)
  rw [show r-1+2=r+1 by ring,show r-1-1=r-2 by ring,show r-1+1=r by ring,
    show r-1+(m:ℂ)+(n:ℂ)+2=r+(m:ℂ)+(n:ℂ)+1 by ring] at h9raw
  change Polynomial.C (1/2:ℂ)*Polynomial.X*Ap*Hm =
    Polynomial.C (-(2*(n:ℂ)+1))*F*E+Polynomial.C (r+(m:ℂ)+(n:ℂ)+1)*H*Am at h9raw
  -- Work directly in the raw normalization; the top coefficient in the
  -- fourth discrete relation and the bottom coefficient in the first occur
  -- with opposite signs in the sum of the two differential Toda equations.
  have h10 : 2*Am*Bm=Fm*H+Hm*F := by
    have h:=masudaPolynomial_product_10a m n (r-1)
    rw [show r-1-1=r-2 by ring,show r-1+1=r by ring] at h
    change 2*Am*Bm=Fm*H+F*Hm at h
    linear_combination h
  have hW : 4*W=Ap*Bm-Am*Bp := masudaPolynomial_hirota_9b m n r
  have hG : 2*F*H=Ap*Bm+Am*Bp := by
    have h:=masudaPolynomial_product_10b m n r
    change 2*F*H=Am*Bp+Ap*Bm at h
    linear_combination h
  have hT1:=masudaTodaH_zero m (n+1) r
  change 2*Polynomial.X*(F.derivative.derivative*F-F.derivative^2)+2*F.derivative*F+
    (Polynomial.C (1/4:ℂ)*Polynomial.X+Polynomial.C ((r-2*(m:ℂ)-3)/2))*F^2-b*D*Bp=0 at hT1
  have hT2:=masudaVertical_all m n r
  change 2*Polynomial.X*(H.derivative.derivative*H-H.derivative^2)+2*H.derivative*H+
    (Polynomial.C (1/4:ℂ)*Polynomial.X-Polynomial.C ((r+2*(n:ℂ)+1)/2))*H^2+c*Bp*E=0 at hT2
  have hhalf : Polynomial.C (1/2:ℂ)*2=(1:ℂ[X]) := by
    rw [← Polynomial.C_ofNat,←map_mul]; norm_num
  have hquarter : Polynomial.C (1/4:ℂ)*4=(1:ℂ[X]) := by
    rw [← Polynomial.C_ofNat,←map_mul]; norm_num
  have hb : 2*b=Polynomial.C (2*(m:ℂ)+3) := by
    dsimp [b]; rw [← Polynomial.C_ofNat,←map_mul]; congr 1; ring
  have hc : -2*c=Polynomial.C (-(2*(n:ℂ)+1)) := by
    dsimp [c]; rw [← Polynomial.C_ofNat,←map_neg,←map_mul]; congr 1; ring
  have hd : M+N=Polynomial.C ((m:ℂ)+(n:ℂ)+2) := by
    dsimp [M,N]; rw [←map_add]; congr 1; ring
  have he : Polynomial.C ((r-2*(m:ℂ)-3)/2)-Polynomial.C ((r+2*(n:ℂ)+1)/2)=-(M+N) := by
    rw [hd,←map_sub,←map_neg]; congr 1; ring
  rw [←hb] at h8raw
  rw [←hc] at h9raw
  have hlin : 2*(Polynomial.C (r-(m:ℂ)-(n:ℂ)-3)-Polynomial.C (r+(m:ℂ)+(n:ℂ)+1))=-4*(M+N) := by
    rw [hd,←map_sub,←Polynomial.C_ofNat,show (-4:ℂ[X])=Polynomial.C (-4:ℂ) by simp only [map_neg,Polynomial.C_ofNat],←map_mul,←map_mul]
    congr 1
    ring
  have hcombined : 4*(b*D*H^2-c*E*F^2)=
      2*Polynomial.X*(Ap*Bm)*Am-4*(M+N)*Am*F*H := by
    linear_combination -2*H*h8raw-2*F*h9raw-Polynomial.X*Ap*h10+
      (Fm*Ap*H+Ap*Hm*F)*Polynomial.X*hhalf+Am*F*H*hlin
  have hT : 4*todaMoment Polynomial.X F F.derivative F.derivative.derivative
      H H.derivative H.derivative.derivative+
      (Polynomial.X-2*(M+N))*F^2*H^2 =
      2*Bp*(b*D*H^2-c*E*F^2) := by
    unfold todaMoment
    linear_combination 2*H^2*hT1+2*F^2*hT2-Polynomial.X*F^2*H^2*hquarter-2*F^2*H^2*he
  have hX : Ap*Bm=F*H+2*W := by
    apply mul_left_cancel₀ (show (2:ℂ[X])≠0 by norm_num)
    linear_combination -hG-hW
  have hY : Am*Bp=F*H-2*W := by
    apply mul_left_cancel₀ (show (2:ℂ[X])≠0 by norm_num)
    linear_combination -hG+hW
  have hprod : 4*Bp*(b*D*H^2-c*E*F^2)=
      2*Polynomial.X*(Ap*Bm)*(Am*Bp)-4*(M+N)*(Am*Bp)*F*H := by
    linear_combination Bp*hcombined
  rw [hX,hY] at hprod
  have hmoment : 8*(todaMoment Polynomial.X F F.derivative F.derivative.derivative
      H H.derivative H.derivative.derivative-(M+N)*W*F*H+Polynomial.X*W^2)=0 := by
    linear_combination hprod+2*hT
  have hzero := (mul_eq_zero.mp hmoment).resolve_left (by norm_num)
  change todaBilinear Polynomial.X (Polynomial.C ((m:ℂ)+(n:ℂ)+2))
      F F.derivative F.derivative.derivative H H.derivative H.derivative.derivative=0
  rw [←hd]
  apply mul_left_cancel₀ (mul_ne_zero (masudaPolynomial_ne (m+1) (n+1) r) (masudaPolynomial_ne m n r))
  rw [mul_zero,todaMoment_eq]
  exact hzero
/-- The raw anti-diagonal differential Hirota identity, including every
boundary pair and all complex parameters. -/
theorem masudaMixedToda_anti (m n : ℕ) (r : ℂ) :
    let F := Rm (m+1) n r
    let H := Rm m (n+1) r
    todaBilinear Polynomial.X (Polynomial.C ((m:ℂ)-(n:ℂ)))
      F F.derivative F.derivative.derivative H H.derivative H.derivative.derivative=0 := by
  let F:=Rm (m+1) n r
  let H:=Rm m (n+1) r
  let U:=Rm (m+1) (n+1) (r-1)
  let Up:=Rm (m+1) (n+1) (r+1)
  let V:=Rm m n (r-1)
  let Vp:=Rm m n (r+1)
  let Fm:=Rm (m+1) n (r-2)
  let Hm:=Rm m (n+1) (r-2)
  let Hp:=Rm m (n+1) (r+2)
  let P:=Rm (m+1) (n+2) r
  let D:=Rm (m+2) n (r-1)
  let E:=Rm m (n+2) (r+1)
  let b:ℂ[X]:=Polynomial.C ((2*(m:ℂ)+3)/2)
  let c:ℂ[X]:=Polynomial.C ((2*(n:ℂ)+3)/2)
  let M:ℂ[X]:=Polynomial.C ((m:ℂ)+(n:ℂ)+3)
  let d:ℂ[X]:=Polynomial.C ((m:ℂ)-(n:ℂ))
  let W:=masudaW F H
  have h19:=masudaPolynomial_bilinear_46_first m n (r-1)
  rw [show r-1+2=r+1 by ring,show r-1-1=r-2 by ring,show r-1+1=r by ring,
    show r-1+(m:ℂ)+(n:ℂ)+3=r+(m:ℂ)+(n:ℂ)+2 by ring] at h19
  change Polynomial.C (1/2:ℂ)*Polynomial.X*Up*Hm =
    Polynomial.C (-(2*(n:ℂ)+3))*P*V+Polynomial.C (r+(m:ℂ)+(n:ℂ)+2)*H*U at h19
  have h20:=masudaPolynomial_bilinear_46_fifth m n (r+1)
  rw [show r+1-2=r-1 by ring,show r+1-1=r by ring,show r+1+1=r+2 by ring,
    show r+1-(m:ℂ)-(n:ℂ)-3=r-(m:ℂ)-(n:ℂ)-2 by ring] at h20
  change Polynomial.C (1/2:ℂ)*Polynomial.X*U*Hp =
    Polynomial.C (-(2*(n:ℂ)+3))*P*Vp+Polynomial.C (r-(m:ℂ)-(n:ℂ)-2)*H*Up at h20
  have h21:=masudaPolynomial_bilinear_46_sixth m n (r+1)
  rw [show r+1-2=r-1 by ring,show r+1-1=r by ring,show r+1+1=r+2 by ring] at h21
  change Polynomial.C (1/2:ℂ)*Polynomial.X*U*Hp =
    Polynomial.C (-(2*(n:ℂ)+3))*E*F+Polynomial.C (r+1-(m:ℂ)+(n:ℂ))*H*Up at h21
  have h22:=masudaPolynomial_bilinear_46_seventh m n (r+1)
  rw [show r+1-3=r-2 by ring,show r+1-2=r-1 by ring,show r+1-1=r by ring,
    show r+1-(m:ℂ)+(n:ℂ)-2=r-(m:ℂ)+(n:ℂ)-1 by ring] at h22
  change Polynomial.C (1/2:ℂ)*Polynomial.X*Up*Fm =
    Polynomial.C (2*(m:ℂ)+3)*D*H-Polynomial.C (r-(m:ℂ)+(n:ℂ)-1)*F*U at h22
  have h23 : 2*U*V=Fm*H+F*Hm := by
    have h:=masudaPolynomial_product_10b m n (r-1)
    rw [show r-1-1=r-2 by ring,show r-1+1=r by ring] at h
    exact h
  have hW : 4*W=Up*V-U*Vp := masudaPolynomial_hirota_9a m n r
  have hG : 2*F*H=Up*V+U*Vp := by
    have h:=masudaPolynomial_product_10a m n r
    change 2*F*H=U*Vp+Up*V at h
    linear_combination h
  have hT1:=masudaTodaH_zero m n r
  change 2*Polynomial.X*(F.derivative.derivative*F-F.derivative^2)+2*F.derivative*F+
    (Polynomial.C (1/4:ℂ)*Polynomial.X+Polynomial.C ((r-2*(m:ℂ)-3)/2))*F^2-b*D*Vp=0 at hT1
  have hT2:=masudaTodaV_zero m n r
  change 2*Polynomial.X*(H.derivative.derivative*H-H.derivative^2)+2*H.derivative*H+
    (Polynomial.C (1/4:ℂ)*Polynomial.X-Polynomial.C ((r+2*(n:ℂ)+3)/2))*H^2+c*E*V=0 at hT2
  have hhalf : Polynomial.C (1/2:ℂ)*2=(1:ℂ[X]) := by
    rw [← Polynomial.C_ofNat,←map_mul]; norm_num
  have hquarter : Polynomial.C (1/4:ℂ)*4=(1:ℂ[X]) := by
    rw [← Polynomial.C_ofNat,←map_mul]; norm_num
  have hb : 2*b=Polynomial.C (2*(m:ℂ)+3) := by
    dsimp [b]; rw [← Polynomial.C_ofNat,←map_mul]; congr 1; ring
  have hc : -2*c=Polynomial.C (-(2*(n:ℂ)+3)) := by
    dsimp [c]; rw [← Polynomial.C_ofNat,←map_neg,←map_mul]; congr 1; ring
  have he : Polynomial.C ((r-2*(m:ℂ)-3)/2)-Polynomial.C ((r+2*(n:ℂ)+3)/2)=-M := by
    dsimp [M]; rw [←map_sub,←map_neg]; congr 1; ring
  have hbmc : b+c=M := by
    dsimp [b,c,M]; rw [←map_add]; congr 1; ring
  have hbsc : b-c=d := by
    dsimp [b,c,d]; rw [←map_sub]; congr 1; ring
  rw [←hc] at h19 h20 h21
  rw [←hb] at h22
  have hlin1 : Polynomial.C (r-(m:ℂ)+(n:ℂ)-1)-Polynomial.C (r+(m:ℂ)+(n:ℂ)+2)=-2*b := by
    rw [←map_sub,show -2*b=-(2*b) by ring,hb,←map_neg]; congr 1; ring
  have hlin2 : Polynomial.C (r-(m:ℂ)-(n:ℂ)-2)-Polynomial.C (r+1-(m:ℂ)+(n:ℂ))=-2*c := by
    rw [←map_sub,hc]; congr 1; ring
  have hcomb : 4*(b*D*Vp*H^2-c*E*V*F^2)=
      2*Polynomial.X*(Up*V)*(U*Vp)-4*F*H*(c*(Up*V)+b*(U*Vp)) := by
    linear_combination -2*F*Vp*h19+2*F*V*h20-2*F*V*h21-2*H*Vp*h22-
      Polynomial.X*Up*Vp*h23+Polynomial.X*Up*Vp*(F*Hm+H*Fm)*hhalf+
      2*F*H*U*Vp*hlin1+2*F*H*Up*V*hlin2
  have hT : 4*todaMoment Polynomial.X F F.derivative F.derivative.derivative
      H H.derivative H.derivative.derivative+
      (Polynomial.X-2*M)*F^2*H^2 =
      2*(b*D*Vp*H^2-c*E*V*F^2) := by
    unfold todaMoment
    linear_combination 2*H^2*hT1+2*F^2*hT2-Polynomial.X*F^2*H^2*hquarter-2*F^2*H^2*he
  have hX : Up*V=F*H+2*W := by
    apply mul_left_cancel₀ (show (2:ℂ[X])≠0 by norm_num)
    linear_combination -hG-hW
  have hY : U*Vp=F*H-2*W := by
    apply mul_left_cancel₀ (show (2:ℂ[X])≠0 by norm_num)
    linear_combination -hG+hW
  rw [hX,hY] at hcomb
  have hmoment : 8*(todaMoment Polynomial.X F F.derivative F.derivative.derivative
      H H.derivative H.derivative.derivative-d*W*F*H+Polynomial.X*W^2)=0 := by
    linear_combination hcomb+2*hT-4*F^2*H^2*hbmc+8*F*H*W*hbsc
  have hzero := (mul_eq_zero.mp hmoment).resolve_left (by norm_num)
  change todaBilinear Polynomial.X d F F.derivative F.derivative.derivative H H.derivative H.derivative.derivative=0
  apply mul_left_cancel₀ (mul_ne_zero (masudaPolynomial_ne (m+1) n r) (masudaPolynomial_ne m (n+1) r))
  rw [mul_zero,todaMoment_eq]
  exact hzero
/-- The cleared Toda bilinear expression scales with the product of the
two constant polynomial normalizations. -/
theorem todaBilinear_scale (k l : ℂ) (d f g : ℂ[X]) :
    todaBilinear Polynomial.X d
      (Polynomial.C k*f) (Polynomial.C k*f).derivative (Polynomial.C k*f).derivative.derivative
      (Polynomial.C l*g) (Polynomial.C l*g).derivative (Polynomial.C l*g).derivative.derivative =
    Polynomial.C k*Polynomial.C l*todaBilinear Polynomial.X d
      f f.derivative f.derivative.derivative g g.derivative g.derivative.derivative := by
  simp only [Polynomial.derivative_mul,Polynomial.derivative_C,zero_mul,zero_add]
  unfold todaBilinear
  ring

/-- Published Lemma 7.1 with the exact monic Umemura polynomials, for all
nonnegative adjacent indices and every complex parameter. -/
theorem umemuraMixedToda_diagonal (m n : ℕ) (a : ℂ) :
    let f := umemura (m+1) (n+1) a
    let g := umemura m n (a+2)
    todaBilinear Polynomial.X (Polynomial.C ((m:ℂ)+(n:ℂ)+2))
      f f.derivative f.derivative.derivative g g.derivative g.derivative.derivative=0 := by
  let r:ℂ := -a-((m:ℂ)+(n:ℂ)+2)
  have h:=masudaMixedToda_diagonal m n r
  simp only [masudaPolynomial] at h
  have h1 : -r-((m+1+(n+1):ℕ):ℂ)=a := by dsimp [r]; push_cast; ring
  have h2 : -r-((m+n:ℕ):ℂ)=a+2 := by dsimp [r]; push_cast; ring
  rw [h1,h2,todaBilinear_scale] at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero (masudaBridgeFactor_ne _ _)))
      (Polynomial.C_ne_zero.mpr (inv_ne_zero (masudaBridgeFactor_ne _ _))))

/-- Published Lemma 7.2 with the exact monic Umemura polynomials, for all
nonnegative adjacent indices and every complex parameter. -/
theorem umemuraMixedToda_anti (m n : ℕ) (a : ℂ) :
    let f := umemura (m+1) n a
    let g := umemura m (n+1) a
    todaBilinear Polynomial.X (Polynomial.C ((m:ℂ)-(n:ℂ)))
      f f.derivative f.derivative.derivative g g.derivative g.derivative.derivative=0 := by
  let r:ℂ := -a-((m:ℂ)+(n:ℂ)+1)
  have h:=masudaMixedToda_anti m n r
  simp only [masudaPolynomial] at h
  have h1 : -r-((m+1+n:ℕ):ℂ)=a := by dsimp [r]; push_cast; ring
  have h2 : -r-((m+(n+1):ℕ):ℂ)=a := by dsimp [r]; push_cast; ring
  rw [h1,h2,todaBilinear_scale] at h
  exact (mul_eq_zero.mp h).resolve_left
    (mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero (masudaBridgeFactor_ne _ _)))
      (Polynomial.C_ne_zero.mpr (inv_ne_zero (masudaBridgeFactor_ne _ _))))
end
end LaguerreDiscriminant
