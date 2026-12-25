module
public import LaguerreFactorialProducts
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

def vertexWeight (m n j q:ℕ) : ℂ :=
    ((q.factorial*((m+n-q).factorial):ℂ)⁻¹) *
      (if q<j then ((j-q-1).factorial:ℂ) else 1) *
      ((q-j).factorial:ℂ)⁻¹

theorem vertexFactorialFormula_weights (m n j r:ℕ) :
    vertexFactorialFormula m n j r =
      (-1:ℂ)^(vertexSignExponent j n r) *
      ((Matrix.vandermonde fun i:Fin n=>(minExponent j r i.val:ℂ)).det)^2 *
      (∏ i:Fin n,((m+i.val+1-j).factorial:ℂ)) *
      (∏ i:Fin n,vertexWeight m n j (minExponent j r i.val)) := by
  unfold vertexFactorialFormula vertexWeight
  simp_rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_inv_distrib]
  ring

theorem vertexWeight_left (m n t:ℕ) (ht:t<m+1) :
    vertexWeight m (n+1) (m+1) t =
      ((m-t).factorial:ℂ)/((t.factorial:ℂ)*((m+1+n-t).factorial:ℂ)) := by
  unfold vertexWeight
  rw [if_pos ht,show m+1-t-1=m-t by omega,show t-(m+1)=0 by omega,Nat.factorial_zero,Nat.cast_one,inv_one,mul_one,
    show m+(n+1)-t=m+1+n-t by omega]
  ring

theorem vertexWeight_right (m n t:ℕ) (ht:t≤n) :
    vertexWeight m (n+1) (m+1) (m+1+n-t) =
      ((1:ℂ)/((m+1+n-t).factorial*(t.factorial):ℂ))/((n-t).factorial:ℂ) := by
  unfold vertexWeight
  rw [if_neg (by omega),mul_one,show m+(n+1)-(m+1+n-t)=t by omega,show m+1+n-t-(m+1)=n-t by omega]
  ring

theorem coalescent_ratio_closed (m n t:ℕ) (hm:t<m+1) (ht:t≤n) :
    -vertexFactorialFormula m (n+1) (m+1) (t+1)/vertexFactorialFormula m (n+1) (m+1) t =
      (-1:ℂ)^(n+t+2)*
        ((t.factorial:ℂ)*((m+1+n-2*t).factorial:ℂ)*((m+n-2*t).factorial:ℂ))^2 /
        (((m+1+n-t).factorial:ℂ)^2*((m-t).factorial:ℂ)*((n-t).factorial:ℂ)) := by
  let M:=m+1
  let b:=M+n-t
  let v : Fin n→ℂ := fun i=>minExponent M t i.val
  let e:=moveLastPerm n t ht
  obtain ⟨hprev,hnext⟩ := minimalList_common_append M n t hm ht
  change (fun i:Fin (n+1)=>(minExponent M t i.val:ℂ))=Fin.snoc (α:=fun _=>ℂ) v (b:ℂ) at hprev
  change (fun i:Fin (n+1)=>(minExponent M (t+1) (e i).val:ℂ))=Fin.snoc (α:=fun _=>ℂ) v (t:ℂ) at hnext
  have hprevV : (Matrix.vandermonde fun i:Fin (n+1)=>(minExponent M t i.val:ℂ)).det =
      (Matrix.vandermonde v).det*(∏ i:Fin n,((b:ℂ)-v i)) := by
    rw [hprev,vandermonde_append]
  have hnextV : (Matrix.vandermonde fun i:Fin (n+1)=>(minExponent M (t+1) i.val:ℂ)).det^2 =
      ((Matrix.vandermonde v).det*(∏ i:Fin n,((t:ℂ)-v i)))^2 := by
    rw [←vandermonde_square_permute _ e,hnext,vandermonde_append]
  let w := vertexWeight m (n+1) M
  have hprevW : (∏ i:Fin (n+1),w (minExponent M t i.val)) =
      (∏ i:Fin n,w (minExponent M t i.val))*w b := by
    rw [Fin.prod_univ_castSucc]
    congr 1
    unfold b minExponent
    simp [show ¬n<t by omega]
  have hnextW : (∏ i:Fin (n+1),w (minExponent M (t+1) i.val)) =
      (∏ i:Fin n,w (minExponent M t i.val))*w t := by
    rw [←Fintype.prod_equiv e (fun i:Fin (n+1)=>w (minExponent M (t+1) (e i).val)) (fun i=>w (minExponent M (t+1) i.val)) (by intro i;rfl)]
    rw [Fin.prod_univ_castSucc]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      congr 1
      apply Nat.cast_injective (R:=ℂ)
      have he := congrFun hnext i.castSucc
      simpa [v] using he
    · congr 1
      apply Nat.cast_injective (R:=ℂ)
      have he := congrFun hnext (Fin.last n)
      simpa using he
  have hden : vertexFactorialFormula m (n+1) M t≠0 := by
    rw [←vertexCoeff_factorial (by unfold M;omega) (by omega) (by unfold M;omega)]
    exact deformedWronskian_vertex_nonzero (by unfold M;omega) (by omega) (by unfold M;omega)
  have hsign : vertexSignExponent M (n+1) t=vertexSignExponent M (n+1) (t+1)+(n-t+1) := by
    simpa only [Nat.add_sub_cancel,show n+1-(t+1)+1=n-t+1 by omega] using
      vertexSignExponent_adjacent (j:=M) (n:=n+1) (r:=t+1) (by omega) (by omega) (by unfold M;omega)
  apply (div_eq_iff (by exact hden)).mpr
  rw [vertexFactorialFormula_weights,vertexFactorialFormula_weights]
  change -((-1:ℂ)^(vertexSignExponent M (n+1) (t+1))*_ *_*(∏ i:Fin (n+1), w (minExponent M (t+1) i.val))) = _ *
    ((-1:ℂ)^(vertexSignExponent M (n+1) t)*_ *_*(∏ i:Fin (n+1), w (minExponent M t i.val)))
  rw [hprevW,hnextW,hprevV,hnextV,hsign,pow_add]
  unfold w b M
  rw [vertexWeight_left _ _ _ hm,vertexWeight_right _ _ _ ht,common_max_product _ _ _ hm ht,common_min_product _ _ _ hm ht]
  rw [show m+1-t-1=m-t by omega,show m+1+n-2*t-1=m+n-2*t by omega]
  have hpar : (-1:ℂ)^(n+t+2)*(-1:ℂ)^(n-t+1)=-1 := by
    rw [←pow_add,show n+t+2+(n-t+1)=2*n+3 by omega,pow_add,pow_mul]
    norm_num
  have hs : ((-1:ℂ)^(n-t))^2=1 := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
  set A : ℂ := (t.factorial:ℂ)
  set B : ℂ := ((m+1+n-t).factorial:ℂ)
  set C : ℂ := ((m+1+n-2*t).factorial:ℂ)
  set E : ℂ := ((m+n-2*t).factorial:ℂ)
  set F : ℂ := ((m-t).factorial:ℂ)
  set G : ℂ := ((n-t).factorial:ℂ)
  set sgn : ℂ := (-1:ℂ)^(vertexSignExponent (m+1) (n+1) (t+1))
  set p : ℂ := (-1:ℂ)^(n+t+2)
  set q : ℂ := (-1:ℂ)^(n-t+1)
  set r : ℂ := (-1:ℂ)^(n-t)
  have hA : A≠0 := factorial_complex_nonzero _
  have hB : B≠0 := factorial_complex_nonzero _
  have hC : C≠0 := factorial_complex_nonzero _
  have hE : E≠0 := factorial_complex_nonzero _
  have hF : F≠0 := factorial_complex_nonzero _
  have hG : G≠0 := factorial_complex_nonzero _
  have hpq : p*q= -1 := hpar
  have hr2 : r^2=1 := hs
  let V := (Matrix.vandermonde v).det
  let K : ℂ := ∏ i:Fin (n+1),((m+i.val+1-(m+1)).factorial:ℂ)
  let W : ℂ := ∏ i:Fin n,vertexWeight m (n+1) (m+1) (minExponent (m+1) t i.val)
  have hpform : (-1:ℂ)^(n+t)*(-1:ℂ)^2=p := by rw [←pow_add]
  have hqform : (-1:ℂ)^(vertexSignExponent (m+1) (n+1) (t+1)+(n-t+1))=sgn*q := by rw [pow_add]
  rw [hpform,hqform]
  change -(sgn*(V*(A*r*E/F))^2*K*(W*(F/(A*B)))) =
      (p*(A*C*E)^2/(B^2*F*G)) * ((sgn*q)*(V*(B/C*G))^2*K*(W*((1/(B*A))/G)))
  have hl : -(sgn*(V*(A*r*E/F))^2*K*(W*(F/(A*B)))) =
      -(sgn*V^2*A*E^2*K*W/(F*B))*r^2 := by
    field_simp [hA,hB,hF]
  have hright : (p*(A*C*E)^2/(B^2*F*G)) * ((sgn*q)*(V*(B/C*G))^2*K*(W*((1/(B*A))/G))) =
      (p*q)*(sgn*V^2*A*E^2*K*W/(F*B)) := by
    field_simp [hA,hB,hC,hF,hG]
  rw [hl,hright,hr2,hpq]
  ring


def closedRatio (m n:ℕ) (i:Fin (min (m+1) n)) : ℂ :=
    let t := i.val
    (-1:ℂ)^(n+t+1) *
      ((t.factorial:ℂ)*((m+n-2*t).factorial:ℂ)*((m+n-2*t-1).factorial:ℂ))^2 /
        (((m+n-t).factorial:ℂ)^2*((m-t).factorial:ℂ)*((n-t-1).factorial:ℂ))

theorem factorialRatios_closed (m n:ℕ) (hn:0<n) :
    factorialRatios m n=closedRatio m n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  funext i
  unfold factorialRatios closedRatio
  have ht : i.val≤k := by have := i.isLt;omega
  have hm : i.val<m+1 := by have := i.isLt;omega
  rw [coalescent_ratio_closed m k i.val hm ht]
  simp only [Nat.succ_eq_add_one]
  simp only [show m+(k+1)-2*i.val=m+1+k-2*i.val by omega,
    show m+1+k-2*i.val-1=m+k-2*i.val by omega,
    show m+(k+1)-i.val=m+1+k-i.val by omega,
    show k+1-i.val-1=k-i.val by omega,
    show k+1+i.val+1=k+i.val+2 by omega]

end
end LaguerreDiscriminant
