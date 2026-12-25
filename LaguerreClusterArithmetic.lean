module
public import LaguerreContinuousCoeffs
@[expose] public section
namespace LaguerreDiscriminant
open Finset
noncomputable section

theorem sum_max_weights (h : ℕ→ℕ) (p : ℕ) :
    (∑ i∈range p,∑ j∈range p,h (max i j)) =
      ∑ i∈range p,(2*i+1)*h i := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have hinner : (∑ i∈range p,∑ j∈range (p+1),h (max i j)) =
        (∑ i∈range p,∑ j∈range p,h (max i j)) + p*h p := by
      simp only [Finset.sum_range_succ,Finset.sum_add_distrib]
      congr 1
      calc
        _ = ∑ i∈range p,h p := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [max_eq_right (Nat.le_of_lt (mem_range.mp hi))]
        _ = p*h p := by simp
    have hlast : (∑ j∈range (p+1),h (max p j)) = (p+1)*h p := by
      calc
        _ = ∑ j∈range (p+1),h p := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [max_eq_left (by have := mem_range.mp hj;omega)]
        _ = _ := by simp
    rw [Finset.sum_range_succ] at hlast
    rw [hinner,hlast,ih,Finset.sum_range_succ]
    ring

theorem quotient_order_monotone {a b L : ℕ} (ha : 0<a) (hb : 0<b)
    (haL : a∣L) (hbL : b∣L) (h : b ≤ a) (hL : 0<L) :
    L/a ≤ L/b := by
  have hm1 := Nat.div_mul_cancel haL
  have hm2 := Nat.div_mul_cancel hbL
  by_contra hnot
  have hlt : L/b<L/a := by omega
  have hx := Nat.mul_lt_mul_of_pos_right hlt hb
  rw [hm2] at hx
  have hy := Nat.mul_le_mul_left (L/a) h
  rw [hm1] at hy
  omega

theorem scaled_pair_weight {p L : ℕ} (H : Fin p→ℕ)
    (hpos : ∀ i, 0<H i) (hanti : Antitone H)
    (hdvd : ∀ i,H i∣L) (hL : 0<L)
    (i j : Fin p) :
    H i*H j*min (L/H i) (L/H j)=L*H (max i j) := by
  rcases le_total i j with h|h
  · have hH := hanti h
    rw [min_eq_left (quotient_order_monotone (hpos i) (hpos j) (hdvd i) (hdvd j) hH hL),
      max_eq_right h]
    calc
      _ = (L/H i*H i)*H j := by ring
      _ = _ := by rw [Nat.div_mul_cancel (hdvd i)]
  · have hH := hanti h
    rw [min_eq_right (quotient_order_monotone (hpos j) (hpos i) (hdvd j) (hdvd i) hH hL),
      max_eq_left h]
    calc
      _ = (L/H j*H j)*H i := by ring
      _ = _ := by rw [Nat.div_mul_cancel (hdvd j)]

theorem sigma_clusterOrder {p L : ℕ} (H : Fin p→ℕ) (S : Fin p→Finset ℂ)
    (hcard : ∀ i,(S i).card=H i) (hpos : ∀ i,0<H i) (hanti : Antitone H)
    (hdvd : ∀ i,H i∣L) (hL : 0<L) :
    let I := Σ i, (S i : Type)
    let q : I→ℕ := fun i=>L/H i.1
    (∑ i : I,∑ j∈Finset.univ.erase i,min (q i) (q j)) =
      L*((∑ i : Fin p,(2*i.val+1)*H i)-p) := by
  classical
  dsimp
  let I := Σ i, (S i : Type)
  let q : I→ℕ := fun i=>L/H i.1
  change (∑ i : I,∑ j∈Finset.univ.erase i,min (q i) (q j))=_
  let A := ∑ i:I,∑ j∈Finset.univ.erase i,min (q i) (q j)
  have htotal : A+(∑ i : I,q i) = ∑ i : I,∑ j : I,min (q i) (q j) := by
    unfold A
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = (∑ j∈Finset.univ.erase i,min (q i) (q j))+min (q i) (q i) := by rw [min_self]
      _ = _ := Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have hdiag : (∑ i : I,q i)=L*p := by
    unfold I q
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ i : Fin p,L := by
        apply Finset.sum_congr rfl
        intro i hi
        change (∑ _ : S i,L/H i)=L
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,hcard]
        simp only [nsmul_eq_mul]
        change H i*(L/H i)=L
        rw [mul_comm,Nat.div_mul_cancel (hdvd i)]
      _ = _ := by simp [mul_comm]
  have hmain : (∑ i : I,∑ j : I,min (q i) (q j)) =
      L*(∑ i : Fin p,(2*i.val+1)*H i) := by
    unfold I q
    rw [Fintype.sum_sigma]
    simp_rw [Fintype.sum_sigma]
    have hh : (∑ i : Fin p,∑ (_ : S i),∑ j : Fin p,∑ (_ : S j),min (L/H i) (L/H j)) =
        ∑ i : Fin p,∑ j : Fin p,H i*H j*min (L/H i) (L/H j) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,hcard,nsmul_eq_mul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      change H i*(H j*min (L/H i) (L/H j))=H i*H j*min (L/H i) (L/H j)
      ring
    rw [hh]
    simp_rw [scaled_pair_weight H hpos hanti hdvd hL,←Finset.mul_sum]
    congr 1
    let F : ℕ→ℕ := fun i=>if hi : i<p then H ⟨i,hi⟩ else 0
    have hF (i : Fin p) : F i.val=H i := by simp [F,i.isLt]
    have he : (∑ i : Fin p,∑ j : Fin p,H (max i j)) =
        ∑ i∈range p,∑ j∈range p,F (max i j) := by
      have he' : ∀ i : Fin p, ∑ j : Fin p,H (max i j) = ∑ j∈range p,F (max i.val j) := by
        intro i
        rw [←Fin.sum_univ_eq_sum_range (fun j : ℕ=>F (max i.val j))]
        apply Finset.sum_congr rfl
        intro j hj
        change H (max i j)=F (max i j).val
        exact (hF (max i j)).symm
      simp_rw [he']
      exact Fin.sum_univ_eq_sum_range (fun i : ℕ => ∑ j∈range p,F (max i j)) p
    rw [he,sum_max_weights]
    rw [←Fin.sum_univ_eq_sum_range (fun i : ℕ=>(2*i+1)*F i)]
    simp_rw [hF]
  rw [hdiag,hmain] at htotal
  change A=_
  rw [Nat.mul_sub]
  omega

end
end LaguerreDiscriminant
