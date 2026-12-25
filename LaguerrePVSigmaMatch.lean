module
public import LaguerrePVHamiltonian
public import LaguerrePVInfinityAlgebra
public import LaguerreRationalInfinity
public import LaguerreMasudaPVAntiLog
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section
set_option maxHeartbeats 3000000

def sigmaBase (a b c : ℂ) : RF := rt^2/16-rc (a+b+c)*rt/4+rc (a*b)
def sigmaLog (f : ℂ[X]) (a b c : ℂ) : RF := rt*ld (rp f)+sigmaBase a b c

theorem sigmaBase_deriv (a b c:ℂ) : rd (sigmaBase a b c)=rt/8-rc (a+b+c)/4 := by
  have h16 : rd (16:RF)=0 := by simpa only [map_ofNat] using rd_c (16:ℂ)
  have h4 : rd (4:RF)=0 := by simpa only [map_ofNat] using rd_c (4:ℂ)
  unfold sigmaBase
  rw [rd_add,rd_sub,rd_div,rd_div,rd_pow,rd_mul,rd_c,rd_c,rd_t,h16,h4]
  norm_num
  ring

theorem mobius_q_ne (L : RF) (hm : 2*L-1≠0) (hp:2*L+1≠0) :
    let q:RF:=(2*L+1)/(2*L-1)
    q≠0 ∧ q-1≠0 := by
  dsimp
  refine ⟨div_ne_zero hp hm,?_⟩
  rw [show (2*L+1)/(2*L-1)-1=2/(2*L-1) by field_simp [hm];ring]
  exact div_ne_zero (by norm_num) hm

theorem mobius_q_deriv (L : RF) (hm:2*L-1≠0) :
    rd ((2*L+1)/(2*L-1))=-4*rd L/(2*L-1)^2 := by
  rw [rd_div,rd_add,rd_sub,rd_mul,rd_two,zero_mul,zero_add,rd_one,add_zero,sub_zero]
  ring

theorem mobius_p_value (L : RF) (a b c:ℂ) (hm:2*L-1≠0) (hp:2*L+1≠0) :
    let q:RF:=(2*L+1)/(2*L-1)
    pvP q (ld q) a b c =
      (rt*(-4*rd L/(2*L-1)^2)+pvG q a b c)/(2*q*(q-1)^2) := by
  let q : RF := (2*L+1)/(2*L-1)
  have hq : q≠0 := div_ne_zero hp hm
  have hqD : q*ld q=rd q := by unfold ld;field_simp [hq]
  change pvP q (ld q) a b c=_
  unfold pvP
  rw [mul_assoc,hqD,mobius_q_deriv L hm]

theorem vanInf_sigmaH_correction (L : RF) (a b c D : ℂ)
    (hm:2*L-1≠0) (hp:2*L+1≠0)
    (hL:VanishInf L) (hl:VanishInf (rt*L-rc D)) :
    let q:RF:=(2*L+1)/(2*L-1)
    let p:=pvP q (ld q) a b c
    let T:=((a-b+c)^2+2*D*(a-b-c)-D^2)/4
    VanishInf (4*(1-4*L^2)*(pvH q p a b c-sigmaBase a b c-rc T)) := by
  let q:RF:=(2*L+1)/(2*L-1)
  let p:=pvP q (ld q) a b c
  let T:ℂ:=((a-b+c)^2+2*D*(a-b-c)-D^2)/4
  let l:=rt*L
  let w:=rt*rd L
  let A:=rc a
  let B:=rc b
  let Cc:=rc c
  let Dd:=rc D
  let Tr:=rc T
  have hE := sigmaMobius_infinity rt L (rd L) A B Cc Dd hm hp
  dsimp at hE
  have hG' : pvG q a b c=(B+Cc)*q^2-(A+B+Cc-rt)*q+A := by
    simp only [pvG,A,B,Cc,map_add]
  have hT : Tr=((A-B+Cc)^2+2*Dd*(A-B-Cc)-Dd^2)/4 := by
    dsimp [Tr,T,A,B,Cc,Dd]
    simp only [map_add,map_sub,map_mul,map_div₀,map_pow,map_ofNat]
  have hbase : sigmaBase a b c=rt^2/16-(A+B+Cc)*rt/4+A*B := by
    simp only [sigmaBase,A,B,Cc,map_add,map_mul]
  have hAlg : 4*(1-4*L^2)*(pvH q p a b c-sigmaBase a b c-Tr)=
      (l-Dd)*(2*(A-B-Cc)-l-Dd)+4*L^2*(l^2-2*l*(A-B-Cc)+A^2+2*A*B-2*A*Cc+(B-Cc)^2+4*Tr)+
      4*L*((B-Cc)^2-A^2)-4*w^2 := by
    unfold pvH
    change 4*(1-4*L^2)*(q*(q-1)^2*p^2-pvG q a b c*p+rc (b*c)*q-sigmaBase a b c-Tr)=_
    rw [hbase,hT,hG',show rc (b*c)=B*Cc by simp [B,Cc,map_mul]]
    dsimp [p,l,w]
    rw [mobius_p_value L a b c hm hp,hG']
    exact hE
  change VanishInf (4*(1-4*L^2)*(pvH q p a b c-sigmaBase a b c-Tr))
  rw [hAlg]
  have hsmallL2 := vanInf_pow hL 2 (by omega)
  have hl' : VanishInf (l-Dd):=hl
  have hlB : BoundInf l := by
    rw [show l=(l-Dd)+Dd by ring]
    exact boundInf_add hl'.bound (boundInf_const D)
  have hw : VanishInf w:=rd_rt_vanishInf hL
  apply vanInf_sub
  · apply vanInf_add
    · apply vanInf_add
      · apply vanInf_mul_bound hl'
        exact boundInf_sub (boundInf_sub (boundInf_mul (boundInf_nat 2)
          (boundInf_sub (boundInf_sub (boundInf_const a) (boundInf_const b)) (boundInf_const c))) hlB)
          (boundInf_const D)
      · apply vanInf_mul_bound (bound_mul_vanInf (boundInf_nat 4) hsmallL2)
        have ba : BoundInf A := boundInf_const a
        have bb : BoundInf B := boundInf_const b
        have bc : BoundInf Cc := boundInf_const c
        have bT : BoundInf Tr := boundInf_const T
        have bdiff := boundInf_sub (boundInf_sub ba bb) bc
        have b1 := boundInf_sub (boundInf_pow hlB 2)
          (boundInf_mul (boundInf_mul (boundInf_nat 2) hlB) bdiff)
        have b2 := boundInf_add b1 (boundInf_pow ba 2)
        have b3 := boundInf_add b2 (boundInf_mul (boundInf_mul (boundInf_nat 2) ba) bb)
        have b4 := boundInf_sub b3 (boundInf_mul (boundInf_mul (boundInf_nat 2) ba) bc)
        have b5 := boundInf_add b4 (boundInf_pow (boundInf_sub bb bc) 2)
        exact boundInf_add b5 (boundInf_mul (boundInf_nat 4) bT)
    · apply vanInf_mul_bound (bound_mul_vanInf (boundInf_nat 4) hL)
      exact boundInf_sub (boundInf_pow (boundInf_sub (boundInf_const b) (boundInf_const c)) 2)
        (boundInf_pow (boundInf_const a) 2)
  · exact bound_mul_vanInf (boundInf_nat 4) (vanInf_pow hw 2 (by omega))

/-- Exact transfer from the actual Möbius rational solution and mixed Toda
identity to its polynomial logarithmic sigma representation. The equality
constant is fixed by rational degree at infinity. -/
theorem sigmaLog_from_PV (f g : ℂ[X]) (a b c D : ℂ) (hf:f≠0) (hg:g≠0)
    (hdeg:(f.natDegree:ℂ)-(g.natDegree:ℂ)=D)
    (hParam:a-b-c=D+1)
    (hT:((a-b+c)^2+2*D*(a-b-c)-D^2)/4=(f.natDegree:ℂ))
    (hToda:rd (rt*(ld (rp f)+ld (rp g)))=
      rc D*(ld (rp f)-ld (rp g))-rt*(ld (rp f)-ld (rp g))^2)
    (hm:2*(ld (rp f)-ld (rp g))-1≠0) (hp:2*(ld (rp f)-ld (rp g))+1≠0)
    (hPV: let L:=ld (rp f)-ld (rp g)
      let q:RF:=(2*L+1)/(2*L-1)
      rd (ld q)= -(ld q)/rt+(1/2+1/(q-1))*(ld q)^2+
        rc (a-b-c-1)/rt-(q+1)/(2*(q-1))+
          (q-1)^2*(rc ((b-c)^2/2)-rc (a^2/2)/q^2)/rt^2) :
    rfSigmaEq (sigmaLog f a b c) a b c := by
  let F:=rp f
  let H0:=rp g
  let L:=ld F-ld H0
  let q:RF:=(2*L+1)/(2*L-1)
  let p:=pvP q (ld q) a b c
  let S:=rc (a+b+c)
  have hq:=mobius_q_ne L hm hp
  have hc:=pvCanonical q a b c hq.1 hq.2 hPV
  have hH:=pvHamiltonian_sigma q p a b c hc.1 hc.2
  have hP : rd (pvH q p a b c)=rt/2*(rd L-L^2)+
      (rc D+1)/2*L+rt/8-S/4 := by
    rw [hH.1]
    unfold p
    rw [mobius_p_value L a b c hm hp]
    have h:=sigmaMobius_derivative rt L (rd L) (rc a) (rc b) (rc c) hm hp
    dsimp at h
    have hG : pvG q a b c=(rc b+rc c)*q^2-(rc a+rc b+rc c-rt)*q+rc a := by
      simp only [pvG,map_add]
    rw [hG]
    have hparam : rc a-rc b-rc c=rc D+1 := by rw [←map_sub,←map_sub,hParam,map_add,map_one]
    have hparam' : RatFunc.C a-RatFunc.C b-RatFunc.C c=rc D+1 := hparam
    rw [hparam'] at h
    simpa only [S,map_add,q,RatFunc.algebraMap_eq_C] using h
  have hsum : rd (rt*ld F)+rd (rt*ld H0)=rc D*L-rt*L^2 := by
    change rd (rt*(ld F+ld H0))=rc D*L-rt*L^2 at hToda
    rwa [mul_add,rd_add] at hToda
  have hdiff : rd (rt*ld F)-rd (rt*ld H0)=L+rt*rd L := by
    rw [←rd_sub,←mul_sub]
    change rd (rt*L)=_
    rw [rd_mul,rd_t,one_mul]
  have hC : rd (sigmaLog f a b c)=rt/2*(rd L-L^2)+(rc D+1)/2*L+rt/8-S/4 := by
    unfold sigmaLog
    rw [rd_add,sigmaBase_deriv]
    change rd (rt*ld F)+ (rt/8-S/4)=_
    linear_combination (hsum+hdiff)/2
  have hdiff0 : rd (sigmaLog f a b c-pvH q p a b c)=0 := by rw [rd_sub,hC,hP,sub_self]
  obtain ⟨Cgap,hgap⟩:=rd_eq_zero_const _ hdiff0
  have hL : VanishInf L := vanInf_sub (ld_vanishInf hf) (ld_vanishInf hg)
  have hl : VanishInf (rt*L-rc D) := by
    have h1:=ld_inf_degree hf
    have h2:=ld_inf_degree hg
    have he : rt*L-rc D=(rt*ld F-rc (f.natDegree:ℂ))-(rt*ld H0-rc (g.natDegree:ℂ)) := by
      rw [←hdeg,map_sub]
      dsimp [L]
      ring
    rw [he]
    exact vanInf_sub h1 h2
  have hcorr:=vanInf_sigmaH_correction L a b c D hm hp hL hl
  change VanishInf (4*(1-4*L^2)*(pvH q p a b c-sigmaBase a b c-rc (((a-b+c)^2+2*D*(a-b-c)-D^2)/4))) at hcorr
  rw [hT] at hcorr
  have hKb : BoundInf (4*(1-4*L^2)) :=
    boundInf_mul (boundInf_nat 4) (boundInf_sub (by simpa using boundInf_nat 1)
      (boundInf_mul (boundInf_nat 4) (boundInf_pow hL.bound 2)))
  have hfInf := bound_mul_vanInf hKb (ld_inf_degree hf)
  have hsmall : VanishInf (4*(1-4*L^2)*(sigmaLog f a b c-pvH q p a b c)) := by
    have he : 4*(1-4*L^2)*(sigmaLog f a b c-pvH q p a b c)=
      4*(1-4*L^2)*(rt*ld (rp f)-rc (f.natDegree:ℂ))-
      4*(1-4*L^2)*(pvH q p a b c-sigmaBase a b c-rc (f.natDegree:ℂ)) := by
      unfold sigmaLog
      ring
    rw [he]
    exact vanInf_sub hfInf hcorr
  rw [hgap] at hsmall
  have hCsmall : VanishInf (16*L^2*rc Cgap) := by
    exact vanInf_mul_bound (bound_mul_vanInf (boundInf_nat 16) (vanInf_pow hL 2 (by omega))) (boundInf_const Cgap)
  have hcsmall:=vanInf_add hsmall hCsmall
  have heq : 4*(1-4*L^2)*rc Cgap+16*L^2*rc Cgap=rc (4*Cgap) := by
    simp only [map_mul,map_ofNat];ring
  rw [heq] at hcsmall
  have hgap0 : Cgap=0 := (mul_eq_zero.mp (vanInf_const_zero hcsmall)).resolve_left (by norm_num)
  rw [hgap0,map_zero] at hgap
  rw [sub_eq_zero.mp hgap]
  exact hH.2

end
end LaguerreDiscriminant
