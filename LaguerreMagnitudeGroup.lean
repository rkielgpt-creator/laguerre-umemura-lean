module
public import LaguerreRatioClosed
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem groupPairProduct_norm (h:ℕ) (a:ℂ) : ‖groupPairProduct h a‖=‖a‖ := by
  unfold groupPairProduct
  simp

theorem fullGroupProduct_norm {p:ℕ} (h:Fin p→ℕ) (a:Fin p→ℂ) :
    ‖fullGroupProduct h a‖ =
      ∏ i : Fin p, (h i:ℝ)^(h i)*‖a i‖^(h i-1+2*∑ j∈univ.filter (fun j:Fin p=>i<j),h j) := by
  classical
  unfold fullGroupProduct
  rw [norm_prod]
  simp_rw [norm_prod]
  let D : Fin p→Fin p→ℝ := fun i j=>if i=j then (h i:ℝ)^(h i)*‖a i‖^(h i-1) else 1
  let U : Fin p→Fin p→ℝ := fun i j=>if i<j then ‖a i‖^(h j) else 1
  have he (i j:Fin p) :
      ‖(if i=j then (h i:ℂ)^(h i)*(groupPairProduct (h i) (a i))^(h i-1)
        else if i<j then groupCrossProduct (h i) (h j) (a i)
        else (-1:ℂ)^(h i*h j)*groupCrossProduct (h j) (h i) (a j))‖=D i j*U i j*U j i := by
    rcases lt_trichotomy i j with hij|hij|hij
    · simp [D,U,ne_of_lt hij,hij,not_lt_of_ge hij.le,groupCrossProduct,groupPairProduct_norm]
    · subst j
      simp [D,U,groupPairProduct_norm]
    · simp [D,U,ne_of_gt hij,hij,not_lt_of_ge hij.le,groupCrossProduct,groupPairProduct_norm]
  simp_rw [he,Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f:=fun i j=>U j i)]
  have hD (i:Fin p) : (∏ j:Fin p,D i j)=(h i:ℝ)^(h i)*‖a i‖^(h i-1) := by
    rw [Finset.prod_eq_single i]
    · simp [D]
    · intro j hj hne
      simp [D,Ne.symm hne]
    · simp
  have hU (i:Fin p) : (∏ j:Fin p,U i j)=‖a i‖^(∑ j∈univ.filter (fun j:Fin p=>i<j),h j) := by
    unfold U
    rw [←Finset.prod_filter,Finset.prod_pow_eq_pow_sum]
  simp_rw [hD,hU]
  rw [←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
  conv_rhs => rw [←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [pow_add,pow_mul]
  ring

theorem edgeWidth_tail_sum (M N:ℕ) (i:Fin (min M N)) :
    (∑ j∈univ.filter (fun j:Fin (min M N)=>i<j), edgeWidth M N (j.val+1)) =
      (M-(i.val+1))*(N-(i.val+1)) := by
  classical
  let p := min M N
  let r := i.val+1
  have hrM : r≤M := by unfold r; have := i.isLt;omega
  have hrN : r≤N := by unfold r; have := i.isLt;omega
  have hrp : r≤p := by unfold r p; have := i.isLt;omega
  have he : (∑ j∈univ.filter (fun j:Fin p=>i<j),edgeWidth M N (j.val+1)) =
      ∑ j∈range (p-r),edgeWidth (M-r) (N-r) (j+1) := by
    rw [Finset.sum_filter]
    change (∑ a:Fin p,if i.val<a.val then edgeWidth M N (a.val+1) else 0)=_
    rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>if i.val<j then edgeWidth M N (j+1) else 0)]
    rw [show p=r+(p-r) by omega,Finset.sum_range_add]
    have hz : (∑ j∈range r,if i.val<j then edgeWidth M N (j+1) else 0)=0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [if_neg (by have := Finset.mem_range.mp hj; unfold r at *;omega)]
    rw [hz,zero_add,show r+(p-r)-r=p-r by omega]
    apply Finset.sum_congr rfl
    intro j hj
    rw [if_pos (by unfold r;omega)]
    unfold edgeWidth
    omega
  change (∑ j∈univ.filter (fun j:Fin p=>i<j),edgeWidth M N (j.val+1))=_
  rw [he,show p-r=min (M-r) (N-r) by unfold p;omega,edgeWidth_sum_min]

end
end LaguerreDiscriminant
