module
public import LaguerreShortMagnitude
@[expose] public section
namespace LaguerreDiscriminant
open Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem signed_prod {ι:Type*} (s:Finset ι) (f:ι→ℂ) (e:ι→ℕ)
    (h:∀ i∈s, f i=(-1:ℂ)^(e i)*(‖f i‖:ℂ)) :
    (∏ i∈s,f i)=(-1:ℂ)^(∑ i∈s,e i)*(‖∏ i∈s,f i‖:ℂ) := by
  classical
  rw [norm_prod,Complex.ofReal_prod,←Finset.prod_pow_eq_pow_sum,←Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl h

theorem closedRatio_signed (m n:ℕ) (i:Fin (min (m+1) n)) :
    closedRatio m n i=(-1:ℂ)^(n+i.val+1)*(‖closedRatio m n i‖:ℂ) := by
  rw [closedRatio_norm]
  unfold closedRatio edgeRatioMagnitude edgeWidth
  have he : m+1+n+1-2*(i.val+1)=m+n-2*i.val := by have := i.isLt;omega
  rw [he,show m+1+n-i.val-1=m+n-i.val by omega,show m+1-i.val-1=m-i.val by omega]
  push_cast
  ring

def groupSign (M N:ℕ) (i j:Fin (min M N)) : ℕ :=
  let h := fun k:Fin (min M N)=>edgeWidth M N (k.val+1)
  let e := fun k:Fin (min M N)=>h k+1+N+k.val+1
  if i=j then e i*(h i-1)
  else if i<j then e i*(h j)
  else h i*h j+e j*(h i)

def groupSignSum (M N:ℕ) : ℕ := ∑ i:Fin (min M N),∑ j:Fin (min M N),groupSign M N i j

theorem fullGroupProduct_signed (m n:ℕ) (hn:0<n) :
    fullGroupProduct (fun i:Fin (min (m+1) n)=>edgeWidth (m+1) n (i.val+1)) (factorialRatios m n) =
      (-1:ℂ)^(groupSignSum (m+1) n) *
      (‖fullGroupProduct (fun i:Fin (min (m+1) n)=>edgeWidth (m+1) n (i.val+1)) (factorialRatios m n)‖:ℂ) := by
  classical
  rw [factorialRatios_closed m n hn]
  let h : Fin (min (m+1) n)→ℕ := fun i=>edgeWidth (m+1) n (i.val+1)
  let a := closedRatio m n
  let f : Fin (min (m+1) n)→Fin (min (m+1) n)→ℂ := fun i j=>
    if i=j then (h i:ℂ)^(h i)*(groupPairProduct (h i) (a i))^(h i-1)
    else if i<j then groupCrossProduct (h i) (h j) (a i)
    else (-1:ℂ)^(h i*h j)*groupCrossProduct (h j) (h i) (a j)
  have hPair (i:Fin (min (m+1) n)) :
      groupPairProduct (h i) (a i)=(-1:ℂ)^(h i+1+n+i.val+1)*(‖a i‖:ℂ) := by
    unfold groupPairProduct
    rw [show a i=(-1:ℂ)^(n+i.val+1)*(‖a i‖:ℂ) from closedRatio_signed m n i]
    rw [←mul_assoc,←pow_add]
    have he : h i+1+(n+i.val+1)=h i+1+n+i.val+1 := by omega
    rw [he]
    congr 1
    simp [norm_mul,norm_pow]
  have hf (i j:Fin (min (m+1) n)) : f i j=(-1:ℂ)^(groupSign (m+1) n i j)*(‖f i j‖:ℂ) := by
    unfold f groupSign
    change _ = (-1:ℂ)^(if i=j then (h i+1+n+i.val+1)*(h i-1)
      else if i<j then (h i+1+n+i.val+1)*(h j) else h i*h j+(h j+1+n+j.val+1)*(h i))*_
    rcases lt_trichotomy i j with hij|hij|hij
    · simp only [if_neg (ne_of_lt hij),if_pos hij]
      unfold groupCrossProduct
      rw [hPair,mul_pow,←pow_mul]
      simp [norm_mul,norm_pow,Complex.ofReal_pow]
    · subst j
      simp only [if_pos rfl]
      rw [hPair,mul_pow,←pow_mul]
      simp [norm_mul,norm_pow,Complex.norm_natCast,Complex.ofReal_pow]
      ring
    · simp only [if_neg (ne_of_gt hij),if_neg (not_lt_of_ge hij.le)]
      unfold groupCrossProduct
      rw [hPair,mul_pow,←pow_mul,←mul_assoc,←pow_add]
      simp [norm_mul,norm_pow,Complex.ofReal_pow]
  have hinner (i:Fin (min (m+1) n)) :
      (∏ j,f i j)=(-1:ℂ)^(∑ j,groupSign (m+1) n i j)*(‖∏ j,f i j‖:ℂ) :=
    signed_prod univ (f i) (groupSign (m+1) n i) (fun j _=>hf i j)
  change (∏ i,∏ j,f i j)=(-1:ℂ)^(groupSignSum (m+1) n)*(‖∏ i,∏ j,f i j‖:ℂ)
  exact signed_prod univ (fun i=>∏ j,f i j) (fun i=>∑ j,groupSign (m+1) n i j) (fun i _=>hinner i)

end
end LaguerreDiscriminant
