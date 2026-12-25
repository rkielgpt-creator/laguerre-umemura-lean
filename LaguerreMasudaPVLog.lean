module
public import LaguerreUmemuraPVAlgebra
public import LaguerreRationalDerivative
public import LaguerreMasudaPVCross
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section
set_option maxHeartbeats 1000000

abbrev rr (m n : ℕ) (r : ℂ) : RF := rp (Rm m n r)
theorem rr_ne (m n : ℕ) (r : ℂ) : rr m n r≠0 := rp_ne (masudaPolynomial_ne _ _ _)

theorem rd_two : rd (2:RF)=0 := by
  have h:=rd_c (2:ℂ)
  simpa only [map_ofNat] using h

theorem rt_ne : rt≠0 := rp_ne Polynomial.X_ne_zero

/-- The cleared bilinear equation gives the logarithmic summed Toda equation
in the actual rational-function field. -/
theorem mixedToda_log (f g : ℂ[X]) (d : ℂ) (hf:f≠0) (hg:g≠0)
    (h : todaBilinear Polynomial.X (Polynomial.C d)
      f f.derivative f.derivative.derivative g g.derivative g.derivative.derivative=0) :
    rd (rt*(ld (rp f)+ld (rp g))) =
      rc d*(ld (rp f)-ld (rp g))-rt*(ld (rp f)-ld (rp g))^2 := by
  have h0:=congrArg rp h
  simp only [todaBilinear,map_add,map_sub,map_mul,map_ofNat,map_zero] at h0
  unfold ld
  rw [rd_mul,rd_t,one_mul,rd_add,rd_div,rd_div]
  simp only [rd_poly]
  change rp f.derivative/rp f+rp g.derivative/rp g+
    rt*((rp f.derivative.derivative*rp f-rp f.derivative*rp f.derivative)/(rp f)^2+
       (rp g.derivative.derivative*rp g-rp g.derivative*rp g.derivative)/(rp g)^2)=_
  have hf' := rp_ne hf
  have hg' := rp_ne hg
  field_simp [hf',hg']
  rw [←show rt=rp Polynomial.X from rfl] at h0
  linear_combination rp f*rp g*h0

/-- Both Hirota relations, converted to a split product identity. -/
theorem hirota_split (F H P Q : RF) (hf:F≠0) (hh:H≠0)
    (hG:2*F*H=P+Q) (hW:4*(rd F*H-F*rd H)=P-Q) :
    P=F*H*(1+2*(ld F-ld H)) ∧ Q=F*H*(1-2*(ld F-ld H)) := by
  have hw : F*H*(ld F-ld H)=rd F*H-F*rd H := by
    unfold ld
    field_simp [hf,hh]
  have hW' : 4*F*H*(ld F-ld H)=P-Q := by linear_combination hW+4*hw
  constructor
  · linear_combination -(hG+hW')/2
  · linear_combination -(hG-hW')/2

theorem hinge_log (G P Q L : RF) (hg:G≠0) (hp:P≠0) (hq:Q≠0)
    (hP:P=G*(1+2*L)) (hQ:Q=G*(1-2*L)) :
    1-4*L^2≠0 ∧
    (1-4*L^2)*(ld P-ld Q)=4*rd L ∧
    ld P+ld Q=2*ld G-2*L*(ld P-ld Q) := by
  have hplus : 1+2*L≠0 := by intro h; exact hp (by simp [hP,h])
  have hminus : 1-2*L≠0 := by intro h; exact hq (by simp [hQ,h])
  have hk : 1-4*L^2≠0 := by
    rw [show 1-4*L^2=(1+2*L)*(1-2*L) by ring]
    exact mul_ne_zero hplus hminus
  have hA : ld P=ld G+2*rd L/(1+2*L) := by
    rw [hP,ld_mul hg hplus]
    unfold ld
    rw [rd_add,rd_one,rd_mul,rd_two,zero_mul,zero_add,zero_add]
  have hB : ld Q=ld G-2*rd L/(1-2*L) := by
    rw [hQ,ld_mul hg hminus]
    unfold ld
    rw [rd_sub,rd_one,rd_mul,rd_two,zero_mul,zero_add,zero_sub]
    ring
  refine ⟨hk,?_,?_⟩
  · rw [hA,hB]
    rw [show 1-4*L^2=(1+2*L)*(1-2*L) by ring]
    generalize hA0 : 1+2*L=a at hplus ⊢
    generalize hB0 : 1-2*L=b at hminus ⊢
    field_simp [hplus,hminus]
    rw [←hA0,←hB0]
    ring
  · rw [hA,hB]
    generalize hA0 : 1+2*L=a at hplus ⊢
    generalize hB0 : 1-2*L=b at hminus ⊢
    field_simp [hplus,hminus]
    rw [←hA0,←hB0]
    ring

theorem ld_diff_ne_of_degree {f g : ℂ[X]} (hf:f≠0) (hg:g≠0)
    (hdeg:f.natDegree≠g.natDegree) : ld (rp f)-ld (rp g)≠0 := by
  intro h
  have hz : rd (rp f/rp g)=0 := by
    have hh:=ld_div (rp_ne hf) (rp_ne hg)
    rw [h] at hh
    unfold ld at hh
    exact (div_eq_zero_iff.mp hh).resolve_right (div_ne_zero (rp_ne hf) (rp_ne hg))
  obtain ⟨c,hc⟩ := rd_eq_zero_const _ hz
  have hc' : c≠0 := by intro h0; rw [h0,map_zero] at hc; exact (div_ne_zero (rp_ne hf) (rp_ne hg)) hc
  have he : rp f=rc c*rp g := (div_eq_iff (rp_ne hg)).1 hc
  have hp : f=Polynomial.C c*g := by
    apply RatFunc.algebraMap_injective ℂ
    rw [map_mul]
    exact he
  have := congrArg Polynomial.natDegree hp
  rw [Polynomial.natDegree_C_mul hc'] at this
  exact hdeg this

/-- The actual raw upper-diagonal Umemura pair solves the fifth Painlevé
equation in logarithmic derivative form, all sizes and parameters. -/
theorem masudaDiagonalPV (m n : ℕ) (r : ℂ) :
    let L:=ld (rr (m+1) (n+1) r)-ld (rr m n r)
    let q:RF:=(2*L+1)/(2*L-1)
    let v:=ld q
    let d:=rc ((m:ℂ)-(n:ℂ))
    let D:=rc ((m:ℂ)+(n:ℂ)+2)
    let R:=rc r
    q≠0 ∧ q≠1 ∧
      rd v= -v/rt+(1/2+1/(q-1))*v^2+D/rt-(q+1)/(2*(q-1))+
        (q-1)^2*((d-R)^2/8-(d+R)^2/(8*q^2))/rt^2 := by
  let F:=rr (m+1) (n+1) r
  let H:=rr m n r
  let Ap:=rr (m+1) n (r+1)
  let Am:=rr (m+1) n (r-1)
  let Bp:=rr m (n+1) (r+1)
  let Bm:=rr m (n+1) (r-1)
  let Fp:=rr (m+1) (n+1) (r+2)
  let Fm:=rr (m+1) (n+1) (r-2)
  let Hp:=rr m n (r+2)
  let Hm:=rr m n (r-2)
  let L:=ld F-ld H
  let P:=Ap*Bm
  let Q:=Am*Bp
  let G:=F*H
  let x:=ld Ap-ld Bp
  let y:=ld Am-ld Bm
  let s:=x+y
  let v:=x-y
  let d:=rc ((m:ℂ)-(n:ℂ))
  let D:=rc ((m:ℂ)+(n:ℂ)+2)
  let R:=rc r
  have hf : F≠0 := rr_ne _ _ _
  have hh : H≠0 := rr_ne _ _ _
  have hap : Ap≠0 := rr_ne _ _ _
  have ham : Am≠0 := rr_ne _ _ _
  have hbp : Bp≠0 := rr_ne _ _ _
  have hbm : Bm≠0 := rr_ne _ _ _
  have hg : G≠0 := mul_ne_zero hf hh
  have hp : P≠0 := mul_ne_zero hap hbm
  have hq : Q≠0 := mul_ne_zero ham hbp
  have hG0 : 2*F*H=P+Q := by
    have h:=congrArg rp (masudaPolynomial_product_10b m n r)
    simp only [map_add,map_mul,map_ofNat] at h
    change 2*F*H=Q+P at h
    linear_combination h
  have hW0 : 4*(rd F*H-F*rd H)=P-Q := by
    have h:=congrArg rp (masudaPolynomial_hirota_9b m n r)
    simp only [map_sub,map_mul,map_ofNat] at h
    simpa only [F,H,rd_poly] using h
  have hPQ : P=G*(1+2*L) ∧ Q=G*(1-2*L) := hirota_split F H P Q hf hh hG0 hW0
  have hfold:=hinge_log G P Q L hg hp hq hPQ.1 hPQ.2
  have hv : ld P-ld Q=v := by
    dsimp [P,Q,v,x,y]
    rw [ld_mul hap hbm,ld_mul ham hbp]
    ring
  have hsum : ld P+ld Q=ld Ap+ld Bp+ld Am+ld Bm := by
    dsimp [P,Q]
    rw [ld_mul hap hbm,ld_mul ham hbp]
    ring
  have h10p : 2*Ap*Bp=Fp*H+F*Hp := by
    have h:=congrArg rp (masudaPolynomial_product_10a m n (r+1))
    rw [show r+1-1=r by ring,show r+1+1=r+2 by ring] at h
    simp only [map_mul,map_add,map_ofNat] at h
    change 2*Ap*Bp=F*Hp+Fp*H at h
    linear_combination h
  have h10m : 2*Am*Bm=F*Hm+Fm*H := by
    have h:=congrArg rp (masudaPolynomial_product_10a m n (r-1))
    rw [show r-1-1=r-2 by ring,show r-1+1=r by ring] at h
    simp only [map_mul,map_add,map_ofNat] at h
    change 2*Am*Bm=Fm*H+F*Hm at h
    linear_combination h
  have h9p : 4*(rd Ap*Bp-Ap*rd Bp)=Fp*H-F*Hp := by
    have h:=congrArg rp (masudaPolynomial_hirota_9a m n (r+1))
    rw [show r+1-1=r by ring,show r+1+1=r+2 by ring] at h
    simp only [map_sub,map_mul,map_ofNat] at h
    simpa only [Ap,Bp,rd_poly] using h
  have h9m : 4*(rd Am*Bm-Am*rd Bm)=F*Hm-Fm*H := by
    have h:=congrArg rp (masudaPolynomial_hirota_9a m n (r-1))
    rw [show r-1-1=r-2 by ring,show r-1+1=r by ring] at h
    simp only [map_sub,map_mul,map_ofNat] at h
    simpa only [Am,Bm,rd_poly] using h
  have hpS : Fp*H=Ap*Bp*(1+2*x) ∧ F*Hp=Ap*Bp*(1-2*x) :=
    hirota_split Ap Bp (Fp*H) (F*Hp) hap hbp h10p h9p
  have hmS : F*Hm=Am*Bm*(1+2*y) ∧ Fm*H=Am*Bm*(1-2*y) :=
    hirota_split Am Bm (F*Hm) (Fm*H) ham hbm h10m h9m
  have hCross1 : G*(Fm*Hp-Fp*Hm)=-4*P*Q*s := by
    calc
      G*(Fm*Hp-Fp*Hm)=(Fm*H)*(F*Hp)-(Fp*H)*(F*Hm) := by dsimp [G]; ring
      _ = -4*P*Q*s := by rw [hpS.1,hpS.2,hmS.1,hmS.2]; dsimp [P,Q,s]; ring
  have hCross2 : Fm*Hp-Fp*Hm=-4*G*(1-4*L^2)*s := by
    apply mul_left_cancel₀ hg
    rw [hCross1,hPQ.1,hPQ.2]
    ring
  have hCross0 : rt*(Fm*Hp-Fp*Hm)=-8*d*G+16*R*G*L := by
    have h:=congrArg rp (masudaDiagonal_cross m n r)
    simp only [map_mul,map_add,map_sub,map_ofNat,masudaW] at h
    change rt*(Fm*Hp-Fp*Hm)=8*(rp (Polynomial.C (n:ℂ))-rp (Polynomial.C (m:ℂ)))*F*H+
      16*rp (Polynomial.C r)*(rp (Rm (m+1) (n+1) r).derivative*H-F*rp (Rm m n r).derivative) at h
    have hd : rp (Polynomial.C (n:ℂ))-rp (Polynomial.C (m:ℂ))=-d := by
      change rc (n:ℂ)-rc (m:ℂ)=-rc ((m:ℂ)-(n:ℂ))
      simp only [map_sub];ring
    rw [hd,←rd_poly,←rd_poly] at h
    have hw : rd F*H-F*rd H=G*L := by
      dsimp [G,L,ld]
      field_simp [hf,hh]
    rw [hw] at h
    change rt*(Fm*Hp-Fp*Hm)=8*(-d)*F*H+16*R*(G*L) at h
    dsimp [G] at h ⊢
    linear_combination h
  have hs : rt*(1-4*L^2)*s=2*d-4*R*L := by
    rw [hCross2] at hCross0
    apply mul_left_cancel₀ hg
    linear_combination -hCross0/4
  have hD := mixedToda_log (Rm (m+1) (n+1) r) (Rm m n r) ((m:ℂ)+(n:ℂ)+2)
    (masudaPolynomial_ne _ _ _) (masudaPolynomial_ne _ _ _) (masudaMixedToda_diagonal m n r)
  change rd (rt*(ld F+ld H))=D*L-rt*L^2 at hD
  have hdp := mixedToda_log (Rm (m+1) n (r+1)) (Rm m (n+1) (r+1)) ((m:ℂ)-(n:ℂ))
      (masudaPolynomial_ne _ _ _) (masudaPolynomial_ne _ _ _) (masudaMixedToda_anti m n (r+1))
  have hdm := mixedToda_log (Rm (m+1) n (r-1)) (Rm m (n+1) (r-1)) ((m:ℂ)-(n:ℂ))
      (masudaPolynomial_ne _ _ _) (masudaPolynomial_ne _ _ _) (masudaMixedToda_anti m n (r-1))
  change rd (rt*(ld Ap+ld Bp))=d*x-rt*x^2 at hdp
  change rd (rt*(ld Am+ld Bm))=d*y-rt*y^2 at hdm
  have hsum0 : ld Ap+ld Bp+(ld Am+ld Bm)=2*(ld F+ld H)-2*L*v := by
    have h:=hfold.2.2
    rw [hv,hsum,show ld G=ld F+ld H from ld_mul hf hh] at h
    linear_combination h
  have hdiff:=congrArg (fun u : RF=>rd (rt*u)) hsum0
  rw [mul_add,rd_add,hdp,hdm] at hdiff
  rw [show rt*(2*(ld F+ld H)-2*L*v)=2*(rt*(ld F+ld H))-2*(rt*L*v) by ring,
    rd_sub,rd_mul (2:RF) (rt*(ld F+ld H)),rd_mul (2:RF) (rt*L*v),
    rd_two,zero_mul,zero_add,hD,rd_mul (rt*L) v,rd_mul rt L,rd_t,one_mul] at hdiff
  have he : -2*(L*v+rt*rd L*v+rt*L*rd v)=
      d*s-rt*(s^2+v^2)/2-2*D*L+2*rt*L^2 := by
    dsimp [s,v] at *
    linear_combination -hdiff
  have hL : L≠0 := by
    apply ld_diff_ne_of_degree (masudaPolynomial_ne _ _ _) (masudaPolynomial_ne _ _ _)
    rw [masudaPolynomial_degree,masudaPolynomial_degree]
    have h1:=masudaD_twice (m+1) (n+1)
    have h2:=masudaD_twice m n
    intro h
    change masudaD (m+1) (n+1)=masudaD m n at h
    nlinarith
  have hK := hfold.1
  have hm : 2*L-1≠0 := by
    intro h
    apply hK
    linear_combination -(2*L+1)*h
  have hpl : 2*L+1≠0 := by
    intro h
    apply hK
    linear_combination -(2*L-1)*h
  have hv1 : (1-4*L^2)*v=4*rd L := by
    rw [←hv]
    exact hfold.2.1
  have hPV := pvLog_mobius rt L v (rd v) d D R rt_ne hm hpl
    (pvLog_from_fold rt L (rd L) v (rd v) s d D R rt_ne hL hK hs hv1 he)
  dsimp at hPV
  let q:RF:=(2*L+1)/(2*L-1)
  have hq0 : q≠0 := div_ne_zero hpl hm
  have hq1 : q≠1 := by
    intro heq
    have h : 2*L+1=1*(2*L-1) := (div_eq_iff hm).1 heq
    have hb : (2:RF)=0 := by linear_combination h
    norm_num at hb
  have hQq : q= -P/Q := by
    dsimp [q]
    rw [hPQ.1,hPQ.2]
    have hminus : 1-2*L≠0 := by
      rw [show 1-2*L=-(2*L-1) by ring]
      exact neg_ne_zero.mpr hm
    field_simp [hg,hm,hminus]
    ring
  have hqLd : ld q=v := by
    rw [hQq]
    have hh' : -P=rc (-1)*P := by simp
    rw [hh',ld_div (mul_ne_zero (by norm_num) hp) hq,ld_const_mul _ (by norm_num) hp]
    exact hv
  change q≠0 ∧ q≠1 ∧ rd (ld q)= -(ld q)/rt+(1/2+1/(q-1))*(ld q)^2+D/rt-
      (q+1)/(2*(q-1))+(q-1)^2*((d-R)^2/8-(d+R)^2/(8*q^2))/rt^2
  rw [hqLd]
  refine ⟨hq0,hq1,?_⟩
  change rd v= -v/rt+(1/2+1/(q-1))*v^2+D/rt-(q+1)/(2*(q-1))+
        (q-1)^2*((d-R)^2/8-(d+R)^2/(8*q^2))/rt^2
  change rd v= -v/rt+(1/2+1/(q-1))*v^2+D/rt-(q+1)/(2*(q-1))+
        (q-1)^2*((d-R)^2/8+(-(d+R)^2/8)/q^2)/rt^2 at hPV
  rw [div_div,show (d-R)^2/8+(-(d+R)^2)/(8*q^2)=(d-R)^2/8-(d+R)^2/(8*q^2) by ring] at hPV
  exact hPV
end
end LaguerreDiscriminant
