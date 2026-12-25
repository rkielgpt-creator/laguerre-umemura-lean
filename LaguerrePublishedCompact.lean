module
public import LaguerreTotalSign
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem otherExceptionalProduct_signed (m n:ℕ) (hn:0<n) :
    otherExceptionalProduct m n (-(m+1:ℂ))=
      (-1:ℂ)^(leftSignSum m n)*(‖otherExceptionalProduct m n (-(m+1:ℂ))‖:ℂ) := by
  classical
  unfold otherExceptionalProduct
  let s := (range (m+n)).erase m
  let f := fun i:ℕ => (-(m+1:ℂ)+((i+1:ℕ):ℂ))^(exceptionalOrder m n (i+1))
  let e := fun i:ℕ => if i < m then exceptionalOrder m n (i+1) else 0
  have he (i:ℕ) (hi:i∈s) : f i=(-1:ℂ)^(e i)*(‖f i‖:ℂ) := by
    unfold f e
    by_cases hh:i<m
    · rw [if_pos hh,show -(m+1:ℂ)+((i+1:ℕ):ℂ)=-((m-i:ℕ):ℂ) by rw [Nat.cast_sub (by omega)];push_cast;ring]
      rw [←neg_one_mul,mul_pow]
      simp [norm_mul,norm_pow,Complex.norm_natCast,Complex.ofReal_pow]
    · rw [if_neg hh,show -(m+1:ℂ)+((i+1:ℕ):ℂ)=((i-m:ℕ):ℂ) by rw [Nat.cast_sub (by omega)];push_cast;ring]
      simp [norm_pow,Complex.norm_natCast,Complex.ofReal_pow]
  have hs := signed_prod s f e he
  change (∏ i∈s,f i)=(-1:ℂ)^(leftSignSum m n)*(‖∏ i∈s,f i‖:ℂ)
  conv_lhs => rw [hs]
  have hsum : (∑ i∈s,e i)=leftSignSum m n := by
    unfold s e leftSignSum
    rw [←Finset.sum_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_range]
    omega
  rw [hsum]

theorem signed_div (x y:ℂ) (a b:ℕ)
    (hx:x=(-1:ℂ)^a*(‖x‖:ℂ)) (hy:y=(-1:ℂ)^b*(‖y‖:ℂ)) (hyn:y≠0) :
    x/y=(-1:ℂ)^(a+b)*(‖x/y‖:ℂ) := by
  have hnorm : ‖y‖≠0 := norm_ne_zero_iff.mpr hyn
  have hnorm' : (‖y‖:ℂ)≠0 := by exact_mod_cast hnorm
  have hsq : (-1:ℂ)^b*(-1:ℂ)^b=1 := by rw [←mul_pow];norm_num
  apply (div_eq_iff hyn).mpr
  rw [norm_div,Complex.ofReal_div,pow_add]
  calc
    x = (-1:ℂ)^a*(‖x‖:ℂ) := hx
    _ = ((-1:ℂ)^a*(-1:ℂ)^b*((‖x‖:ℂ)/(‖y‖:ℂ)))*((-1:ℂ)^b*(‖y‖:ℂ)) := by
      rw [show ((-1:ℂ)^a*(-1:ℂ)^b*((‖x‖:ℂ)/(‖y‖:ℂ)))*((-1:ℂ)^b*(‖y‖:ℂ))=
          (-1:ℂ)^a*((-1:ℂ)^b*(-1:ℂ)^b)*(‖x‖:ℂ)*((‖y‖:ℂ)⁻¹*(‖y‖:ℂ)) by ring,
        hsq,inv_mul_cancel₀ hnorm',mul_one,mul_one]
    _ = _ := by rw [←hy]

theorem laguerre_published_unified (m n:ℕ) (hn:0<n) (μ:ℂ) :
    (laguerreT m n μ).discr =
      (-1:ℂ)^((m+1)*(n/2)) *
      (laguerreT m n μ).leadingCoeff^(2*(n*(m+1)-1)) *
      (powerVector (m+1+n) (fun j=>shortExponent (m+1) n (j+1)):ℂ) *
      (∏ i∈range (m+n), (μ+n+((i+1:ℕ):ℂ))^(exceptionalOrder m n (i+1))) := by
  rw [laguerre_stock_discriminant_explicit m n hn]
  let D := n*(m+1)
  let c := (laguerreT m n μ).leadingCoeff
  let G := fullGroupProduct (fun i:Fin (min (m+1) n)=>edgeWidth (m+1) n (i.val+1)) (factorialRatios m n)
  let O := otherExceptionalProduct m n (-(m+1:ℂ))
  let V := powerVector (m+1+n) (fun j=>shortExponent (m+1) n (j+1))
  let Q := ∏ i∈range (m+n), (μ+n+((i+1:ℕ):ℂ))^(exceptionalOrder m n (i+1))
  have hc : c≠0 := by
    apply Polynomial.leadingCoeff_ne_zero.mpr
    intro hz
    have hdeg := laguerreT_degree m n μ
    rw [hz,Polynomial.natDegree_zero] at hdeg
    exact (Nat.ne_of_gt (Nat.mul_pos hn (by omega))) hdeg.symm
  have hcc : (laguerreT m n 0).leadingCoeff=c := by unfold c;rw [laguerreT_leadingCoeff,laguerreT_leadingCoeff]
  have hO : O≠0 := otherExceptionalProduct_ne_zero m n
  have hG := fullGroupProduct_signed m n hn
  have hOS := otherExceptionalProduct_signed m n hn
  have hdiv : G/O=(-1:ℂ)^(groupSignSum (m+1) n+leftSignSum m n)*(‖G/O‖:ℂ) :=
    signed_div G O _ _ hG hOS hO
  have hmag : ‖G/O‖=V := fullGroup_quotient_norm_short m n hn
  have hd : 0<D := Nat.mul_pos hn (by omega)
  rw [hcc]
  change (-1:ℂ)^(tri D)*(c^(D+(D-1))*G/O*Q)/c =
    (-1:ℂ)^((m+1)*(n/2))*c^(2*(D-1))*(V:ℂ)*Q
  rw [mul_div_assoc (c^(D+(D-1))) G O,hdiv,hmag]
  have hs : (-1:ℂ)^(tri D)*(-1:ℂ)^(groupSignSum (m+1) n+leftSignSum m n) =
      (-1:ℂ)^((m+1)*(n/2)) := by
    rw [←pow_add,←add_assoc]
    exact neg_one_pow_modEq (totalDiscriminantSign m n hn)
  rw [show D+(D-1)=2*(D-1)+1 by omega,pow_succ]
  calc
    _ = ((-1:ℂ)^(tri D)*(-1:ℂ)^(groupSignSum (m+1) n+leftSignSum m n))*
      c^(2*(D-1))*(V:ℂ)*Q := by field_simp [hc]
    _ = _ := by rw [hs]

end
end LaguerreDiscriminant
