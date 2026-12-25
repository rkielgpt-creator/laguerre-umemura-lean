module
public import LaguerrePVSigmaMatch
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section
set_option maxHeartbeats 2000000

theorem sigmaLog_mul_const (f : ℂ[X]) (k : ℂ) (a b c : ℂ)
    (hf:f≠0) (hk:k≠0) :
    sigmaLog (Polynomial.C k*f) a b c=sigmaLog f a b c := by
  unfold sigmaLog
  rw [map_mul]
  change rt*ld (rc k*rp f)+_=_
  rw [ld_const_mul k hk (rp_ne hf)]

/-- Actual published Proposition 7.3, reindexed by nonnegative lower
adjacent sizes; the rational function is exactly the logarithmic
derivative of the published monic determinant plus its specified quadratic. -/
theorem umemura_sigma_diagonal (m n : ℕ) (κ : ℂ) :
    rfSigmaEq (sigmaLog (umemura (m+1) (n+1) (2*κ))
      ((n:ℂ)+1+κ) (κ-1/2) (-(m:ℂ)-3/2))
      ((n:ℂ)+1+κ) (κ-1/2) (-(m:ℂ)-3/2) := by
  let a:ℂ:=(n:ℂ)+1+κ
  let b:ℂ:=κ-1/2
  let c:ℂ:=-(m:ℂ)-3/2
  let D:ℂ:=(m:ℂ)+(n:ℂ)+2
  let r:ℂ:=-2*κ-D
  let F:=Rm (m+1) (n+1) r
  let G:=Rm m n r
  let L:=ld (rp F)-ld (rp G)
  let q:RF:=(2*L+1)/(2*L-1)
  have hdeg : (F.natDegree:ℂ)-(G.natDegree:ℂ)=D := by
    have h1:=masudaD_twice (m+1) (n+1)
    have h2:=masudaD_twice m n
    have h1' : 2*(masudaD (m+1) (n+1):ℂ)=((m+1:ℕ):ℂ)*((m+2:ℕ):ℂ)+
        ((n+1:ℕ):ℂ)*((n+2:ℕ):ℂ) := by exact_mod_cast h1
    have h2' : 2*(masudaD m n:ℂ)=(m:ℂ)*((m+1:ℕ):ℂ)+(n:ℂ)*((n+1:ℕ):ℂ) := by exact_mod_cast h2
    rw [show F.natDegree=masudaD (m+1) (n+1) from masudaPolynomial_degree _ _ _,
      show G.natDegree=masudaD m n from masudaPolynomial_degree _ _ _]
    dsimp [D]
    push_cast at h1' h2'
    linear_combination (h1'-h2')/2
  have hParam:a-b-c=D+1 := by dsimp [a,b,c,D];ring
  have hT:((a-b+c)^2+2*D*(a-b-c)-D^2)/4=(F.natDegree:ℂ) := by
    have h1:=masudaD_twice (m+1) (n+1)
    have h1' : 2*(masudaD (m+1) (n+1):ℂ)=((m+1:ℕ):ℂ)*((m+2:ℕ):ℂ)+
        ((n+1:ℕ):ℂ)*((n+2:ℕ):ℂ) := by exact_mod_cast h1
    rw [show F.natDegree=masudaD (m+1) (n+1) from masudaPolynomial_degree _ _ _]
    dsimp [a,b,c,D]
    push_cast at h1'
    linear_combination -h1'/2
  have hToda:=mixedToda_log F G D (masudaPolynomial_ne _ _ _) (masudaPolynomial_ne _ _ _)
    (masudaMixedToda_diagonal m n r)
  have hq := (masudaDiagonalPV m n r).1
  change q≠0 at hq
  have hm : 2*L-1≠0 := by intro h;exact hq (by simp [q,h])
  have hp : 2*L+1≠0 := by intro h;exact hq (by simp [q,h])
  have hPVR := (masudaDiagonalPV m n r).2.2
  change rd (ld q)= -(ld q)/rt+(1/2+1/(q-1))*(ld q)^2+rc D/rt-(q+1)/(2*(q-1))+
    (q-1)^2*((rc ((m:ℂ)-(n:ℂ))-rc r)^2/8-
      (rc ((m:ℂ)-(n:ℂ))+rc r)^2/(8*q^2))/rt^2 at hPVR
  have hα : (b-c)^2/2=(((m:ℂ)-(n:ℂ))-r)^2/8 := by dsimp [b,c,r,D];ring
  have hβ : a^2/2=(((m:ℂ)-(n:ℂ))+r)^2/8 := by dsimp [a,r,D];ring
  have hγ : a-b-c-1=D := by rw [hParam];ring
  have hPV : rd (ld q)= -(ld q)/rt+(1/2+1/(q-1))*(ld q)^2+
      rc (a-b-c-1)/rt-(q+1)/(2*(q-1))+
        (q-1)^2*(rc ((b-c)^2/2)-rc (a^2/2)/q^2)/rt^2 := by
    rw [hα,hβ,hγ]
    simp only [map_sub,map_add,map_pow,map_div₀,map_ofNat]
    rw [div_div]
    simpa only [map_sub,map_add,map_ofNat] using hPVR
  have h:=sigmaLog_from_PV F G a b c D (masudaPolynomial_ne _ _ _) (masudaPolynomial_ne _ _ _)
    hdeg hParam hT hToda hm hp hPV
  have hf : F=Polynomial.C (masudaBridgeFactor (m+1) (n+1))⁻¹*umemura (m+1) (n+1) (2*κ) := by
    change masudaPolynomial (m+1) (n+1) r=_
    unfold masudaPolynomial
    rw [show -r-((m+1+(n+1):ℕ):ℂ)=2*κ by dsimp [r,D];push_cast;ring]
  rw [hf,sigmaLog_mul_const _ _ _ _ _ (umemura_monic _ _ _).ne_zero
    (inv_ne_zero (masudaBridgeFactor_ne _ _))] at h
  exact h

/-- Actual published Proposition 7.4, including the pure stack boundary. -/
theorem umemura_sigma_anti (m n : ℕ) (κ : ℂ) :
    rfSigmaEq (sigmaLog (umemura (m+1) n (2*κ))
      (κ-1/2) (κ+(n:ℂ)) (-(m:ℂ)-3/2))
      (κ-1/2) (κ+(n:ℂ)) (-(m:ℂ)-3/2) := by
  let a:ℂ:=κ-1/2
  let b:ℂ:=κ+(n:ℂ)
  let c:ℂ:=-(m:ℂ)-3/2
  let D:ℂ:=(m:ℂ)-(n:ℂ)
  let r:ℂ:=-2*κ-((m:ℂ)+(n:ℂ)+1)
  let F:=Rm (m+1) n r
  let G:=Rm m (n+1) r
  let L:=ld (rp F)-ld (rp G)
  let q:RF:=(2*L+1)/(2*L-1)
  have hdeg : (F.natDegree:ℂ)-(G.natDegree:ℂ)=D := by
    have h1:=masudaD_twice (m+1) n
    have h2:=masudaD_twice m (n+1)
    have h1' : 2*(masudaD (m+1) n:ℂ)=((m+1:ℕ):ℂ)*((m+2:ℕ):ℂ)+
        (n:ℂ)*((n+1:ℕ):ℂ) := by exact_mod_cast h1
    have h2' : 2*(masudaD m (n+1):ℂ)=(m:ℂ)*((m+1:ℕ):ℂ)+((n+1:ℕ):ℂ)*((n+2:ℕ):ℂ) := by exact_mod_cast h2
    rw [show F.natDegree=masudaD (m+1) n from masudaPolynomial_degree _ _ _,
      show G.natDegree=masudaD m (n+1) from masudaPolynomial_degree _ _ _]
    dsimp [D]
    push_cast at h1' h2'
    linear_combination (h1'-h2')/2
  have hParam:a-b-c=D+1 := by dsimp [a,b,c,D];ring
  have hT:((a-b+c)^2+2*D*(a-b-c)-D^2)/4=(F.natDegree:ℂ) := by
    have h1:=masudaD_twice (m+1) n
    have h1' : 2*(masudaD (m+1) n:ℂ)=((m+1:ℕ):ℂ)*((m+2:ℕ):ℂ)+
        (n:ℂ)*((n+1:ℕ):ℂ) := by exact_mod_cast h1
    rw [show F.natDegree=masudaD (m+1) n from masudaPolynomial_degree _ _ _]
    dsimp [a,b,c,D]
    push_cast at h1'
    linear_combination -h1'/2
  have hToda:=mixedToda_log F G D (masudaPolynomial_ne _ _ _) (masudaPolynomial_ne _ _ _)
    (masudaMixedToda_anti m n r)
  have hq := (masudaAntiPV m n r).1
  change q≠0 at hq
  have hm : 2*L-1≠0 := by intro h;exact hq (by simp [q,h])
  have hp : 2*L+1≠0 := by intro h;exact hq (by simp [q,h])
  have hPVR := (masudaAntiPV m n r).2.2
  change rd (ld q)= -(ld q)/rt+(1/2+1/(q-1))*(ld q)^2+rc D/rt-(q+1)/(2*(q-1))+
    (q-1)^2*((rc ((m:ℂ)+(n:ℂ)+2)-rc r)^2/8-
      (rc ((m:ℂ)+(n:ℂ)+2)+rc r)^2/(8*q^2))/rt^2 at hPVR
  have hα : (b-c)^2/2=(((m:ℂ)+(n:ℂ)+2)-r)^2/8 := by dsimp [b,c,r,D];ring
  have hβ : a^2/2=(((m:ℂ)+(n:ℂ)+2)+r)^2/8 := by dsimp [a,r,D];ring
  have hγ : a-b-c-1=D := by rw [hParam];ring
  have hPV : rd (ld q)= -(ld q)/rt+(1/2+1/(q-1))*(ld q)^2+
      rc (a-b-c-1)/rt-(q+1)/(2*(q-1))+
        (q-1)^2*(rc ((b-c)^2/2)-rc (a^2/2)/q^2)/rt^2 := by
    rw [hα,hβ,hγ]
    simp only [map_sub,map_add,map_pow,map_div₀,map_ofNat]
    rw [div_div]
    simpa only [map_sub,map_add,map_ofNat] using hPVR
  have h:=sigmaLog_from_PV F G a b c D (masudaPolynomial_ne _ _ _) (masudaPolynomial_ne _ _ _)
    hdeg hParam hT hToda hm hp hPV
  have hf : F=Polynomial.C (masudaBridgeFactor (m+1) n)⁻¹*umemura (m+1) n (2*κ) := by
    change masudaPolynomial (m+1) n r=_
    unfold masudaPolynomial
    rw [show -r-((m+1+n:ℕ):ℂ)=2*κ by dsimp [r,D];push_cast;ring]
  rw [hf,sigmaLog_mul_const _ _ _ _ _ (umemura_monic _ _ _).ne_zero
    (inv_ne_zero (masudaBridgeFactor_ne _ _))] at h
  exact h
end
end LaguerreDiscriminant
