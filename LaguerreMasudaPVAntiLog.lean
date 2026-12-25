module
public import LaguerreMasudaPVLog
public import LaguerreMasudaPVAntiCross
public import LaguerrePVZeroLog
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section
set_option maxHeartbeats 1000000

theorem masudaAntiPV (m n : ℕ) (r : ℂ) :
    let L:=ld (rr (m+1) n r)-ld (rr m (n+1) r)
    let q:RF:=(2*L+1)/(2*L-1)
    let v:=ld q
    let d:=rc ((m:ℂ)+(n:ℂ)+2)
    let D:=rc ((m:ℂ)-(n:ℂ))
    let R:=rc r
    q≠0 ∧ q≠1 ∧
      rd v= -v/rt+(1/2+1/(q-1))*v^2+D/rt-(q+1)/(2*(q-1))+
        (q-1)^2*((d-R)^2/8-(d+R)^2/(8*q^2))/rt^2 := by
  let F:=rr (m+1) n r
  let H:=rr m (n+1) r
  let Ap:=rr (m+1) (n+1) (r+1)
  let Am:=rr (m+1) (n+1) (r-1)
  let Bp:=rr m n (r+1)
  let Bm:=rr m n (r-1)
  let Fp:=rr (m+1) n (r+2)
  let Fm:=rr (m+1) n (r-2)
  let Hp:=rr m (n+1) (r+2)
  let Hm:=rr m (n+1) (r-2)
  let L:=ld F-ld H
  let P:=Ap*Bm
  let Q:=Am*Bp
  let G:=F*H
  let x:=ld Ap-ld Bp
  let y:=ld Am-ld Bm
  let s:=x+y
  let v:=x-y
  let d:=rc ((m:ℂ)+(n:ℂ)+2)
  let D:=rc ((m:ℂ)-(n:ℂ))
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
    have h:=congrArg rp (masudaPolynomial_product_10a m n r)
    simp only [map_add,map_mul,map_ofNat] at h
    change 2*F*H=Q+P at h
    linear_combination h
  have hW0 : 4*(rd F*H-F*rd H)=P-Q := by
    have h:=congrArg rp (masudaPolynomial_hirota_9a m n r)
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
    have h:=congrArg rp (masudaPolynomial_product_10b m n (r+1))
    rw [show r+1-1=r by ring,show r+1+1=r+2 by ring] at h
    simp only [map_mul,map_add,map_ofNat] at h
    change 2*Ap*Bp=F*Hp+Fp*H at h
    linear_combination h
  have h10m : 2*Am*Bm=F*Hm+Fm*H := by
    have h:=congrArg rp (masudaPolynomial_product_10b m n (r-1))
    rw [show r-1-1=r-2 by ring,show r-1+1=r by ring] at h
    simp only [map_mul,map_add,map_ofNat] at h
    change 2*Am*Bm=Fm*H+F*Hm at h
    linear_combination h
  have h9p : 4*(rd Ap*Bp-Ap*rd Bp)=Fp*H-F*Hp := by
    have h:=congrArg rp (masudaPolynomial_hirota_9b m n (r+1))
    rw [show r+1-1=r by ring,show r+1+1=r+2 by ring] at h
    simp only [map_sub,map_mul,map_ofNat] at h
    simpa only [Ap,Bp,rd_poly] using h
  have h9m : 4*(rd Am*Bm-Am*rd Bm)=F*Hm-Fm*H := by
    have h:=congrArg rp (masudaPolynomial_hirota_9b m n (r-1))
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
    have h:=congrArg rp (masudaAnti_cross m n r)
    simp only [map_mul,map_add,map_sub,map_ofNat,masudaW] at h
    change rt*(Fm*Hp-Fp*Hm)=8*rp (Polynomial.C (-((m:ℂ)+(n:ℂ)+2)))*F*H+
      16*rp (Polynomial.C r)*(rp (Rm (m+1) n r).derivative*H-F*rp (Rm m (n+1) r).derivative) at h
    have hd : rp (Polynomial.C (-((m:ℂ)+(n:ℂ)+2)))=-d := by
      change rc (-((m:ℂ)+(n:ℂ)+2))=-rc ((m:ℂ)+(n:ℂ)+2)
      rw [map_neg]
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
  have hD := mixedToda_log (Rm (m+1) n r) (Rm m (n+1) r) ((m:ℂ)-(n:ℂ))
    (masudaPolynomial_ne _ _ _) (masudaPolynomial_ne _ _ _) (masudaMixedToda_anti m n r)
  change rd (rt*(ld F+ld H))=D*L-rt*L^2 at hD
  have hdp := mixedToda_log (Rm (m+1) (n+1) (r+1)) (Rm m n (r+1)) ((m:ℂ)+(n:ℂ)+2)
      (masudaPolynomial_ne _ _ _) (masudaPolynomial_ne _ _ _) (masudaMixedToda_diagonal m n (r+1))
  have hdm := mixedToda_log (Rm (m+1) (n+1) (r-1)) (Rm m n (r-1)) ((m:ℂ)+(n:ℂ)+2)
      (masudaPolynomial_ne _ _ _) (masudaPolynomial_ne _ _ _) (masudaMixedToda_diagonal m n (r-1))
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
  by_cases hL : L=0
  · have hv0 : v=0 := by
      change (1-4*L^2)*v=4*rd L at hv1
      rw [hL,rd_zero] at hv1
      simpa using hv1
    have hss : s=2*d/rt := by
      change rt*(1-4*L^2)*s=2*d-4*R*L at hs
      rw [hL] at hs
      apply (eq_div_iff rt_ne).2
      simpa [mul_comm] using hs
    have hx : x=d/rt := by
      dsimp [s,v] at hss hv0
      linear_combination (hss+hv0)/2
    have hy : y=d/rt := by
      dsimp [s,v] at hss
      have hv' : x-y=0 := hv0
      linear_combination (hss-hv')/2
    have hdeg : (Rm (m+1) n r).natDegree=(Rm m (n+1) r).natDegree := by
      by_contra hn
      exact ld_diff_ne_of_degree (masudaPolynomial_ne _ _ _) (masudaPolynomial_ne _ _ _) hn hL
    have hmn : m=n := by
      rw [masudaPolynomial_degree,masudaPolynomial_degree] at hdeg
      change masudaD (m+1) n=masudaD m (n+1) at hdeg
      have hh1:=masudaD_twice (m+1) n
      have hh2:=masudaD_twice m (n+1)
      nlinarith
    have hD0 : D=0 := by dsimp [D];rw [hmn,sub_self,map_zero]
    have hDlarge : (m:ℂ)+(n:ℂ)+2≠0 := by
      exact_mod_cast (show m+n+2≠0 by omega)
    have hplus : (r+1)^2=1 := by
      apply special_diag_param ((m:ℂ)+(n:ℂ)+2) (r+1) hDlarge
      have h:=(masudaDiagonalPV m n (r+1)).2.2
      let qx:RF:=(2*x+1)/(2*x-1)
      change rd (ld qx)= -(ld qx)/rt+(1/2+1/(qx-1))*(ld qx)^2+d/rt-
        (qx+1)/(2*(qx-1))+(qx-1)^2*((D-rc (r+1))^2/8-(D+rc (r+1))^2/(8*qx^2))/rt^2 at h
      dsimp only [qx] at h
      rw [hx,hD0] at h
      simpa only [zero_sub,zero_add,neg_sq] using h
    have hminus : (r-1)^2=1 := by
      apply special_diag_param ((m:ℂ)+(n:ℂ)+2) (r-1) hDlarge
      have h:=(masudaDiagonalPV m n (r-1)).2.2
      let qy:RF:=(2*y+1)/(2*y-1)
      change rd (ld qy)= -(ld qy)/rt+(1/2+1/(qy-1))*(ld qy)^2+d/rt-
        (qy+1)/(2*(qy-1))+(qy-1)^2*((D-rc (r-1))^2/8-(D+rc (r-1))^2/(8*qy^2))/rt^2 at h
      dsimp only [qy] at h
      rw [hy,hD0] at h
      simpa only [zero_sub,zero_add,neg_sq] using h
    have hr : r=0 := by linear_combination (hplus-hminus)/4
    have hR0 : R=0 := by dsimp [R];rw [hr,map_zero]
    have hq' : q=-1 := by simp [q,hL]
    rw [hv0,rd_zero,hq',hD0,hR0]
    norm_num
  · have hPV := pvLog_mobius rt L v (rd v) d D R rt_ne hm hpl
      (pvLog_from_fold rt L (rd L) v (rd v) s d D R rt_ne hL hK hs hv1 he)
    dsimp at hPV
    change rd v= -v/rt+(1/2+1/(q-1))*v^2+D/rt-(q+1)/(2*(q-1))+
          (q-1)^2*((d-R)^2/8+(-(d+R)^2/8)/q^2)/rt^2 at hPV
    rw [div_div,show (d-R)^2/8+(-(d+R)^2)/(8*q^2)=(d-R)^2/8-(d+R)^2/(8*q^2) by ring] at hPV
    exact hPV
end
end LaguerreDiscriminant
