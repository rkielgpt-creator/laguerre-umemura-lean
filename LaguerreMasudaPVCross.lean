module
public import LaguerreUmemuraRootSimple
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section

/-- A shifted cross-product identity from the difference of the two exact
Toda equations at the upper diagonal cell, combined with two discrete
Bäcklund relations. No Painlevé equation is presumed. -/
theorem masudaDiagonal_cross (m n : ℕ) (r : ℂ) :
    let F := Rm (m+1) (n+1) r
    let H := Rm m n r
    Polynomial.X*(Rm (m+1) (n+1) (r-2)*Rm m n (r+2)-
      Rm (m+1) (n+1) (r+2)*Rm m n (r-2)) =
      8*Polynomial.C ((n:ℂ)-(m:ℂ))*F*H+16*Polynomial.C r*masudaW F H := by
  let F:=Rm (m+1) (n+1) r
  let H:=Rm m n r
  let Ap:=Rm (m+1) n (r+1)
  let Am:=Rm (m+1) n (r-1)
  let Bp:=Rm m (n+1) (r+1)
  let Bm:=Rm m (n+1) (r-1)
  let Fp:=Rm (m+1) (n+1) (r+2)
  let Fm:=Rm (m+1) (n+1) (r-2)
  let Hp:=Rm m n (r+2)
  let Hm:=Rm m n (r-2)
  let D:=Rm (m+2) (n+1) (r-1)
  let E:=Rm (m+1) (n+2) (r+1)
  let b:ℂ[X]:=Polynomial.C ((2*(m:ℂ)+3)/2)
  let c:ℂ[X]:=Polynomial.C ((2*(n:ℂ)+3)/2)
  let M:ℂ[X]:=Polynomial.C (r-(m:ℂ)+(n:ℂ))
  let W:=masudaW F H
  have h1:=masudaTodaH_zero m (n+1) r
  change 2*Polynomial.X*(F.derivative.derivative*F-F.derivative^2)+2*F.derivative*F+
    (Polynomial.C (1/4:ℂ)*Polynomial.X+Polynomial.C ((r-2*(m:ℂ)-3)/2))*F^2-b*D*Bp=0 at h1
  have h2:=masudaTodaV_zero (m+1) n r
  change 2*Polynomial.X*(F.derivative.derivative*F-F.derivative^2)+2*F.derivative*F+
    (Polynomial.C (1/4:ℂ)*Polynomial.X-Polynomial.C ((r+2*(n:ℂ)+3)/2))*F^2+c*E*Am=0 at h2
  have hcDiff : Polynomial.C ((r-2*(m:ℂ)-3)/2)+Polynomial.C ((r+2*(n:ℂ)+3)/2)=M := by
    dsimp [M]; rw [←map_add]; congr 1; ring
  have hT : M*F^2-b*D*Bp-c*E*Am=0 := by
    linear_combination h1-h2-F^2*hcDiff
  have hA := masudaPolynomial_bilinear_46_fourth m n r
  have hB := masudaPolynomial_bilinear_46_first m n r
  change Polynomial.C (1/2:ℂ)*Polynomial.X*Fm*Ap =
    Polynomial.C (2*(m:ℂ)+3)*D*H-Polynomial.C (r-(m:ℂ)-(n:ℂ)-3)*Am*F at hA
  change Polynomial.C (1/2:ℂ)*Polynomial.X*Fp*Bm =
    Polynomial.C (-(2*(n:ℂ)+3))*E*H+Polynomial.C (r+(m:ℂ)+(n:ℂ)+3)*Bp*F at hB
  have hb : 2*b=Polynomial.C (2*(m:ℂ)+3) := by
    dsimp [b]; rw [←Polynomial.C_ofNat,←map_mul]; congr 1;ring
  have hc : -2*c=Polynomial.C (-(2*(n:ℂ)+3)) := by
    dsimp [c]; rw [←Polynomial.C_ofNat,←map_neg,←map_mul]; congr 1;ring
  rw [←hb] at hA
  rw [←hc] at hB
  have hhalf : 2*Polynomial.C (1/2:ℂ)=(1:ℂ[X]) := by
    rw [←Polynomial.C_ofNat,←map_mul]; norm_num
  have hCoeff : Polynomial.C (r-(m:ℂ)-(n:ℂ)-3)+Polynomial.C (r+(m:ℂ)+(n:ℂ)+3)=2*Polynomial.C r := by
    rw [←map_add,←Polynomial.C_ofNat,←map_mul]; congr 1;ring
  have h10p : 2*Ap*Bp=Fp*H+F*Hp := by
    have h:=masudaPolynomial_product_10a m n (r+1)
    rw [show r+1-1=r by ring,show r+1+1=r+2 by ring] at h
    change 2*Ap*Bp=F*Hp+Fp*H at h
    linear_combination h
  have h10m : 2*Am*Bm=Fm*H+F*Hm := by
    have h:=masudaPolynomial_product_10a m n (r-1)
    rw [show r-1-1=r-2 by ring,show r-1+1=r by ring] at h
    exact h
  have hComb : Polynomial.X*F*(Fm*Hp-Fp*Hm)-8*M*F^2*H+
      8*Polynomial.C r*Am*Bp*F=0 := by
    linear_combination 4*Bp*hA-4*Am*hB-8*H*hT-4*Am*Bp*F*hCoeff-
      Polynomial.X*Fm*h10p+Polynomial.X*Fp*h10m-
      2*Polynomial.X*(Fm*Ap*Bp-Fp*Am*Bm)*hhalf
  have hG : 2*F*H=Ap*Bm+Am*Bp := by
    have h:=masudaPolynomial_product_10b m n r
    change 2*F*H=Am*Bp+Ap*Bm at h
    linear_combination h
  have hW : 4*W=Ap*Bm-Am*Bp := masudaPolynomial_hirota_9b m n r
  have hQ : Am*Bp-F*H+2*W=0 := by
    apply mul_left_cancel₀ (show (2:ℂ[X])≠0 by norm_num)
    linear_combination -hG+hW
  have hM : M-Polynomial.C r-Polynomial.C ((n:ℂ)-(m:ℂ))=0 := by
    dsimp [M]
    rw [←map_sub,←map_sub]
    simp
    ring
  change Polynomial.X*(Fm*Hp-Fp*Hm)=8*Polynomial.C ((n:ℂ)-(m:ℂ))*F*H+16*Polynomial.C r*W
  apply mul_left_cancel₀ (masudaPolynomial_ne (m+1) (n+1) r)
  linear_combination hComb+8*F^2*H*hM-8*Polynomial.C r*F*hQ
end
end LaguerreDiscriminant
