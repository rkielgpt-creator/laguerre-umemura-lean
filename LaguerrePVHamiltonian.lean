module
public import LaguerreRationalDerivative
@[expose] public section
namespace LaguerreDiscriminant
noncomputable section
set_option maxHeartbeats 3000000

/-- Exact conversion from the logarithmic derivative form of Painlevé V
to the polynomial Hamiltonian system, as field algebra. -/
theorem pv_hamiltonian_eliminate {K : Type*} [Field K] [CharZero K]
    (z q v v1 a b c : K) (hz:z≠0) (hq:q≠0) (hq1:q-1≠0)
    (hv : v1 = -v/z+(1/2+1/(q-1))*v^2+(a-b-c-1)/z-
      (q+1)/(2*(q-1))+(q-1)^2*((b-c)^2/2-a^2/(2*q^2))/z^2) :
    let G := (b+c)*q^2-(a+b+c-z)*q+a
    let Gq := 2*(b+c)*q-(a+b+c-z)
    let N := z*q*v+G
    let N1 := q*v+z*(q*v^2+q*v1)+Gq*q*v+q
    let den := 2*q*(q-1)^2
    let den1 := 2*q*v*(q-1)^2+4*q*(q-1)*q*v
    let p := N/den
    z*((N1*den-N*den1)/den^2) =
      -(q-1)*(3*q-1)*p^2+Gq*p-b*c := by
  dsimp
  rw [hv]
  generalize hk : q-1=k at hq1 ⊢
  field_simp [hz,hq,hq1]
  rw [←hk]
  ring

/-- Constants are written as elements of the coefficient field, not
derivative variables. -/
def pvG (q : RF) (a b c : ℂ) : RF :=
  rc (b+c)*q^2-(rc (a+b+c)-rt)*q+rc a

def pvGq (q : RF) (a b c : ℂ) : RF :=
  2*rc (b+c)*q-(rc (a+b+c)-rt)

def pvP (q v : RF) (a b c : ℂ) : RF :=
  (rt*q*v+pvG q a b c)/(2*q*(q-1)^2)

def pvH (q p : RF) (a b c : ℂ) : RF :=
  q*(q-1)^2*p^2-pvG q a b c*p+rc (b*c)*q

def rfSigmaEq (σ : RF) (a b c : ℂ) : Prop :=
    (rt*rd (rd σ))^2 =
      (2*(rd σ)^2+(rc (a+b+c)-rt)*rd σ+σ)^2-
        4*rd σ*(rd σ+rc a)*(rd σ+rc b)*(rd σ+rc c)

theorem pvG_deriv (q : RF) (a b c : ℂ) :
    rd (pvG q a b c)=pvGq q a b c*rd q+q := by
  unfold pvG pvGq
  simp only [rd_add,rd_sub,rd_mul,rd_pow,rd_c,rd_t,zero_mul,zero_add,zero_sub,
    neg_mul,one_mul,Nat.cast_ofNat,Nat.reduceSubDiff, pow_one]
  ring

theorem pvCanonical (q : RF) (a b c : ℂ) (hq:q≠0) (hq1:q-1≠0)
    (hPV : rd (ld q)= -(ld q)/rt+(1/2+1/(q-1))*(ld q)^2+
      rc (a-b-c-1)/rt-(q+1)/(2*(q-1))+
        (q-1)^2*(rc ((b-c)^2/2)-rc (a^2/2)/q^2)/rt^2) :
    let p:=pvP q (ld q) a b c
    rt*rd q=2*q*(q-1)^2*p-pvG q a b c ∧
    rt*rd p=-(q-1)*(3*q-1)*p^2+pvGq q a b c*p-rc (b*c) := by
  let v:=ld q
  let p:=pvP q v a b c
  have hqD : rd q=q*v := by unfold v ld; field_simp [hq]
  have hden : 2*q*(q-1)^2≠0 := mul_ne_zero (mul_ne_zero (by norm_num) hq) (pow_ne_zero _ hq1)
  have hFirst : rt*rd q=2*q*(q-1)^2*p-pvG q a b c := by
    unfold p pvP
    rw [hqD]
    field_simp [hden] <;> ring
  have hN : rd (rt*q*v+pvG q a b c)=q*v+rt*(q*v^2+q*rd v)+pvGq q a b c*q*v+q := by
    rw [rd_add,pvG_deriv,rd_mul,rd_mul rt q,rd_t,one_mul,hqD]
    ring
  have hDen : rd (2*q*(q-1)^2)=2*q*v*(q-1)^2+4*q*(q-1)*q*v := by
    have htwo : rd (2:RF)=0 := by simpa only [map_ofNat] using rd_c (2:ℂ)
    rw [rd_mul,rd_mul (2:RF) q,htwo,zero_mul,zero_add,rd_pow,
      rd_sub,rd_one,sub_zero,hqD]
    norm_num
    ring
  have hP : rd p =
      ((q*v+rt*(q*v^2+q*rd v)+pvGq q a b c*q*v+q)*(2*q*(q-1)^2)-
        (rt*q*v+pvG q a b c)*(2*q*v*(q-1)^2+4*q*(q-1)*q*v))/(2*q*(q-1)^2)^2 := by
    unfold p pvP
    rw [rd_div,hN,hDen]
  have hk : rd v= -v/rt+(1/2+1/(q-1))*v^2+
      (rc a-rc b-rc c-1)/rt-(q+1)/(2*(q-1))+
        (q-1)^2*((rc b-rc c)^2/2-(rc a)^2/(2*q^2))/rt^2 := by
    change rd v = _ at hPV
    simp only [map_sub,map_one,map_div₀,map_pow,map_ofNat] at hPV
    simpa only [div_div] using hPV
  have rt_ne_local : rt≠0 := rp_ne Polynomial.X_ne_zero
  have hAlg := pv_hamiltonian_eliminate rt q v (rd v) (rc a) (rc b) (rc c) rt_ne_local hq hq1 hk
  dsimp at hAlg
  have hG : pvG q a b c=(rc b+rc c)*q^2-(rc a+rc b+rc c-rt)*q+rc a := by
    simp only [pvG,map_add]
  have hGq : pvGq q a b c=2*(rc b+rc c)*q-(rc a+rc b+rc c-rt) := by
    simp only [pvGq,map_add]
  refine ⟨hFirst,?_⟩
  rw [hP,hG,hGq]
  simp only [pvP,hG,map_mul]
  exact hAlg

/-- The sigma equation follows by direct elimination in the polynomial
Hamiltonian, using the actual rational derivative. -/
theorem pvHamiltonian_sigma (q p : RF) (a b c : ℂ)
    (hQ : rt*rd q=2*q*(q-1)^2*p-pvG q a b c)
    (hP : rt*rd p=-(q-1)*(3*q-1)*p^2+pvGq q a b c*p-rc (b*c)) :
    rd (pvH q p a b c)=-q*p ∧ rfSigmaEq (pvH q p a b c) a b c := by
  have hz : rt≠0 := rp_ne Polynomial.X_ne_zero
  have hQ' : rd q=(2*q*(q-1)^2*p-pvG q a b c)/rt := (eq_div_iff hz).2 (by simpa [mul_comm] using hQ)
  have hP' : rd p=(-(q-1)*(3*q-1)*p^2+pvGq q a b c*p-rc (b*c))/rt :=
    (eq_div_iff hz).2 (by simpa [mul_comm] using hP)
  have hD : rd (pvH q p a b c)=-q*p := by
    unfold pvH
    rw [rd_add,rd_sub,rd_mul (q*(q-1)^2) (p^2),rd_mul q ((q-1)^2),
      rd_pow (q-1) 2,rd_pow p 2,rd_sub q 1,rd_one,sub_zero,
      rd_mul (pvG q a b c) p,pvG_deriv,rd_mul (rc (b*c)) q,rd_c,zero_mul,zero_add,hQ',hP']
    simp only [Nat.cast_ofNat,Nat.reduceSubDiff,pow_one]
    field_simp [hz]
    ring
  have hD2 : rt*rd (rd (pvH q p a b c)) =
      -((2*q*(q-1)^2*p-pvG q a b c)*p+q*(-(q-1)*(3*q-1)*p^2+pvGq q a b c*p-rc (b*c))) := by
    rw [hD,show -q*p=-(q*p) by ring,rd_neg,rd_mul]
    linear_combination -p*hQ-q*hP
  refine ⟨hD,?_⟩
  unfold rfSigmaEq
  rw [hD2,hD]
  unfold pvH pvG pvGq
  simp only [map_mul,map_add]
  ring

end
end LaguerreDiscriminant
