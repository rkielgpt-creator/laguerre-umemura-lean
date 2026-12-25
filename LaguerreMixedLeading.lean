module
public import LaguerreMixedOperator
public import WronskianLeading
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix HahnSeries PainleveV Finset
noncomputable section

/-- A Laurent normalization of a polynomial at an arbitrary integer degree. -/
def mixedAtInfinity (q : ℂ[X]) (a : ℤ) : LS :=
  HahnSeries.single a (1:ℂ)*infinityExpansion q

theorem mixedAtInfinity_bound {q : ℂ[X]} {a b : ℤ}
    (h : (q.natDegree:ℤ)≤a-b) :
    Bound (mixedAtInfinity q a) b := by
  have hq := infinityExpansion_bound (p:=q) (D:=q.natDegree) (le_refl _)
  unfold mixedAtInfinity
  have h1 : Bound (HahnSeries.single a (1:ℂ):LS) a := by
    apply bound_of_coeff
    intro i hi
    simp [HahnSeries.coeff_single,ne_of_lt hi,ne_of_gt hi]
  have hm := h1.mul hq
  apply bound_of_coeff
  intro i hi
  exact bound_coeff hm (by omega)

theorem mixedAtInfinity_coeff_zero (q : ℂ[X]) (D : ℕ) :
    (mixedAtInfinity q D).coeff 0=q.coeff D := by
  unfold mixedAtInfinity
  rw [HahnSeries.coeff_single_mul,one_mul,infinityExpansion_coeff,if_pos (by omega)]
  simp

theorem expDerivativeEnd_zero_apply (p : ℂ[X]) :
    expDerivativeEnd 0 p = p.derivative := by
  simp [expDerivativeEnd]

theorem shifted_derivative_zero_of_degree_lt (c : ℂ) (p : ℂ[X]) (i k : ℕ)
    (h : p.natDegree < i) :
    (expDerivativeEnd c^k * expDerivativeEnd 0^i) p=0 := by
  rw [Module.End.mul_apply,expDerivativeEnd_zero,
    Module.End.pow_apply (Polynomial.derivative : PEnd) i p,Polynomial.iterate_derivative_eq_zero h]
  exact map_zero _

/-- All normalized shifted derivative entries, including the case i>D, are
regular and their constant coefficients are the falling factorial value. -/
theorem mixed_normalized_diag (c : ℂ) (p : ℂ[X]) (D i k : ℕ)
    (hD : p.natDegree≤D) :
    let q := (expDerivativeEnd c^k * expDerivativeEnd 0^i) p
    Bound (mixedAtInfinity q ((D:ℤ)-i)) 0 ∧
      (mixedAtInfinity q ((D:ℤ)-i)).coeff 0 =
        c^k*(D.descFactorial i:ℂ)*p.coeff D := by
  dsimp
  by_cases h : i≤D
  · have hd := derivative_then_shifted_degree_bound c p i k
    have hz : ((D:ℕ):ℤ)-i=((D-i:ℕ):ℤ) := by omega
    rw [hz]
    constructor
    · apply mixedAtInfinity_bound
      change (((expDerivativeEnd c^k * expDerivativeEnd 0^i) p).natDegree:ℤ) ≤ ((D-i:ℕ):ℤ)
      exact_mod_cast (hd.trans (Nat.sub_le_sub_right hD i))
    · rw [mixedAtInfinity_coeff_zero]
      exact derivative_then_shifted_top_coeff c p D i k hD h
  · have h0 := shifted_derivative_zero_of_degree_lt c p i k (by omega)
    rw [Module.End.mul_apply] at h0
    rw [h0]
    simp only [mixedAtInfinity,map_zero,mul_zero,HahnSeries.coeff_zero,
      Nat.descFactorial_of_lt (by omega : D < i),Nat.cast_zero,mul_zero]
    constructor
    · apply bound_of_coeff
      intro j hj
      simp
    · ring

/-- If the chosen row order exceeds the normalizing degree budget by at least
one, the normalized cross-block entry has strictly positive valuation. -/
theorem mixed_normalized_cross (c : ℂ) (p : ℂ[X]) (D i k : ℕ) (a : ℤ)
    (hD : p.natDegree≤D) (ha : (D:ℤ)-i<a) :
    Bound (mixedAtInfinity ((expDerivativeEnd c^k * expDerivativeEnd 0^i) p) a) 1 := by
  by_cases h : i≤D
  · have hd := derivative_then_shifted_degree_bound c p i k
    have hh : ((expDerivativeEnd c^k * expDerivativeEnd 0^i) p).natDegree ≤ D-i :=
      hd.trans (Nat.sub_le_sub_right hD i)
    apply mixedAtInfinity_bound
    omega
  · rw [shifted_derivative_zero_of_degree_lt c p i k (by omega)]
    simp only [mixedAtInfinity,map_zero,mul_zero]
    apply bound_of_coeff
    intro j hj
    simp

def mixedRowOperator {m n : ℕ} (i : Fin m ⊕ Fin n) : ℂ[X] :=
  Sum.elim (fun j : Fin m=>leftHermiteRow n j.val)
    (fun j : Fin n=>rightHermiteRow m j.val) i

def mixedRate {m n : ℕ} (i : Fin m ⊕ Fin n) : ℂ :=
  Sum.elim (fun _ : Fin m=>(-1/2:ℂ)) (fun _ : Fin n=>0) i

def mixedRowExp {m n : ℕ} (i : Fin m ⊕ Fin n) : ℤ :=
  Sum.elim (fun j : Fin m=>-(j.val:ℤ))
    (fun j : Fin n=>-(j.val:ℤ)-((m:ℤ)-n)) i

def mixedColExp {m n : ℕ} (D : Fin m ⊕ Fin n→ℕ) (j : Fin m ⊕ Fin n) : ℤ :=
  (D j:ℤ)+Sum.elim (fun _ : Fin m=>(0:ℤ)) (fun _ : Fin n=>(m:ℤ)-n) j

def mixedTransformed {m n : ℕ} (p : Fin m ⊕ Fin n→ℂ[X]) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ[X] :=
  Matrix.of fun i j=>operatorEval (mixedRate j) (mixedRowOperator i) (p j)

def mixedNormalized {m n : ℕ} (p : Fin m ⊕ Fin n→ℂ[X]) (D : Fin m ⊕ Fin n→ℕ) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) LS :=
  Matrix.of fun i j=>mixedAtInfinity (mixedTransformed p i j)
    (mixedRowExp i+mixedColExp D j)

def mixedLeftLead {m n : ℕ} (p : Fin m ⊕ Fin n→ℂ[X]) (D : Fin m ⊕ Fin n→ℕ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j=>(-1/2:ℂ)^n*((D (Sum.inl j)).descFactorial i.val:ℂ)*
    (p (Sum.inl j)).coeff (D (Sum.inl j))

def mixedRightLead {m n : ℕ} (p : Fin m ⊕ Fin n→ℂ[X]) (D : Fin m ⊕ Fin n→ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j=>(1/2:ℂ)^m*((D (Sum.inr j)).descFactorial i.val:ℂ)*
    (p (Sum.inr j)).coeff (D (Sum.inr j))

theorem mixedNormalized_left {m n : ℕ} (p : Fin m ⊕ Fin n→ℂ[X]) (D : Fin m ⊕ Fin n→ℕ)
    (hD : ∀ j,(p j).natDegree≤D j) (i j : Fin m) :
    Bound (mixedNormalized p D (Sum.inl i) (Sum.inl j)) 0 ∧
    (mixedNormalized p D (Sum.inl i) (Sum.inl j)).coeff 0=mixedLeftLead p D i j := by
  simp only [mixedNormalized,mixedTransformed,mixedRate,mixedRowOperator,mixedRowExp,mixedColExp,
    mixedLeftLead,Matrix.of_apply,Sum.elim_inl,add_zero]
  rw [leftHermite_at_left,show -(i.val:ℤ)+(D (Sum.inl j):ℤ)=(D (Sum.inl j):ℤ)-i.val by ring]
  exact mixed_normalized_diag _ _ _ _ _ (hD _)

theorem mixedNormalized_right {m n : ℕ} (p : Fin m ⊕ Fin n→ℂ[X]) (D : Fin m ⊕ Fin n→ℕ)
    (hD : ∀ j,(p j).natDegree≤D j) (i j : Fin n) :
    Bound (mixedNormalized p D (Sum.inr i) (Sum.inr j)) 0 ∧
    (mixedNormalized p D (Sum.inr i) (Sum.inr j)).coeff 0=mixedRightLead p D i j := by
  simp only [mixedNormalized,mixedTransformed,mixedRate,mixedRowOperator,mixedRowExp,mixedColExp,
    mixedRightLead,Matrix.of_apply,Sum.elim_inr]
  rw [rightHermite_at_right,(expDerivativeEnd_commute 0 (1/2)).pow_pow i.val m |>.eq,
    show -(i.val:ℤ)-((m:ℤ)-n)+((D (Sum.inr j):ℤ)+((m:ℤ)-n))=
      (D (Sum.inr j):ℤ)-i.val by ring]
  exact mixed_normalized_diag _ _ _ _ _ (hD _)

theorem mixedNormalized_cross_lr {m n : ℕ} (p : Fin m ⊕ Fin n→ℂ[X]) (D : Fin m ⊕ Fin n→ℕ)
    (hD : ∀ j,(p j).natDegree≤D j) (i : Fin m) (j : Fin n) :
    Bound (mixedNormalized p D (Sum.inl i) (Sum.inr j)) 1 := by
  simp only [mixedNormalized,mixedTransformed,mixedRate,mixedRowOperator,mixedRowExp,mixedColExp,
    Matrix.of_apply,Sum.elim_inl,Sum.elim_inr]
  rw [leftHermite_at_right,(expDerivativeEnd_commute 0 (1/2)).pow_pow n i.val |>.eq]
  apply mixed_normalized_cross _ _ _ _ _ _ (hD _)
  omega

theorem mixedNormalized_cross_rl {m n : ℕ} (p : Fin m ⊕ Fin n→ℂ[X]) (D : Fin m ⊕ Fin n→ℕ)
    (hD : ∀ j,(p j).natDegree≤D j) (i : Fin n) (j : Fin m) :
    Bound (mixedNormalized p D (Sum.inr i) (Sum.inl j)) 1 := by
  simp only [mixedNormalized,mixedTransformed,mixedRate,mixedRowOperator,mixedRowExp,mixedColExp,
    Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,add_zero]
  rw [rightHermite_at_left]
  apply mixed_normalized_cross _ _ _ _ _ _ (hD _)
  omega

theorem mixedNormalized_entry_regular {m n : ℕ} (p : Fin m ⊕ Fin n→ℂ[X]) (D : Fin m ⊕ Fin n→ℕ)
    (hD : ∀ j,(p j).natDegree≤D j) (i j : Fin m ⊕ Fin n) :
    Bound (mixedNormalized p D i j) 0 := by
  rcases i with i|i <;> rcases j with j|j
  · exact (mixedNormalized_left p D hD i j).1
  · apply bound_of_coeff
    intro k hk
    exact bound_coeff (mixedNormalized_cross_lr p D hD i j) (by omega)
  · apply bound_of_coeff
    intro k hk
    exact bound_coeff (mixedNormalized_cross_rl p D hD i j) (by omega)
  · exact (mixedNormalized_right p D hD i j).1

theorem mixedNormalized_det_regular {m n : ℕ} (p : Fin m ⊕ Fin n→ℂ[X]) (D : Fin m ⊕ Fin n→ℕ)
    (hD : ∀ j,(p j).natDegree≤D j) :
    Bound (mixedNormalized p D).det 0 ∧
    (mixedNormalized p D).det.coeff 0=(mixedLeftLead p D).det*(mixedRightLead p D).det := by
  let N : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) Regular :=
    fun i j=>⟨mixedNormalized p D i j,mixedNormalized_entry_regular p D hD i j⟩
  have he : N.det.val = (mixedNormalized p D).det := by
    change Regular.subtype N.det = _
    rw [RingHom.map_det]
    rfl
  constructor
  · exact he ▸ N.det.property
  · rw [←he]
    change constantTerm N.det=_
    rw [RingHom.map_det]
    have hblocks : constantTerm.mapMatrix N = Matrix.fromBlocks (mixedLeftLead p D) 0 0 (mixedRightLead p D) := by
      ext i j
      rcases i with i|i <;> rcases j with j|j
      · exact (mixedNormalized_left p D hD i j).2
      · exact bound_coeff (mixedNormalized_cross_lr p D hD i j) (by omega)
      · exact bound_coeff (mixedNormalized_cross_rl p D hD i j) (by omega)
      · exact (mixedNormalized_right p D hD i j).2
    rw [hblocks,Matrix.det_fromBlocks_zero₂₁]

def mixedDegreeExp {m n : ℕ} (D : Fin m ⊕ Fin n→ℕ) : ℤ :=
  (∑ i : Fin m ⊕ Fin n, mixedRowExp i) + (∑ j : Fin m ⊕ Fin n, mixedColExp D j)

theorem mixedNormalized_factored {m n : ℕ} (p : Fin m ⊕ Fin n→ℂ[X]) (D : Fin m ⊕ Fin n→ℕ) :
    (mixedNormalized p D).det =
      HahnSeries.single (mixedDegreeExp D) (1:ℂ)*infinityExpansion (mixedTransformed p).det := by
  let L : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) LS :=
    diagonal fun i=>HahnSeries.single (mixedRowExp i) (1:ℂ)
  let R : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) LS :=
    diagonal fun j=>HahnSeries.single (mixedColExp D j) (1:ℂ)
  let M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) LS :=
    infinityExpansion.mapMatrix (mixedTransformed p)
  have he : mixedNormalized p D=L*M*R := by
    apply Matrix.ext
    intro i j
    simp only [L,R,M,Matrix.diagonal_mul,Matrix.mul_diagonal,RingHom.mapMatrix_apply,
      Matrix.map_apply,mixedNormalized,Matrix.of_apply,mixedAtInfinity]
    rw [mul_right_comm,HahnSeries.single_mul_single,mul_one]
  rw [he,Matrix.det_mul,Matrix.det_mul]
  have hL : L.det=HahnSeries.single (∑ i:Fin m⊕Fin n,mixedRowExp i) (1:ℂ) := by
    unfold L
    rw [Matrix.det_diagonal,prod_single_one]
  have hR : R.det=HahnSeries.single (∑ j:Fin m⊕Fin n,mixedColExp D j) (1:ℂ) := by
    unfold R
    rw [Matrix.det_diagonal,prod_single_one]
  rw [hL,hR,show M.det=infinityExpansion (mixedTransformed p).det by rw [RingHom.map_det]]
  rw [mul_right_comm,HahnSeries.single_mul_single,mul_one]
  rfl

theorem mixedTransformed_leading {m n : ℕ} (p : Fin m ⊕ Fin n→ℂ[X]) (D : Fin m ⊕ Fin n→ℕ)
    (hD : ∀ j,(p j).natDegree≤D j)
    (hne : (mixedLeftLead p D).det*(mixedRightLead p D).det≠0) :
    ((mixedTransformed p).det.natDegree:ℤ)=mixedDegreeExp D ∧
    (mixedTransformed p).det.leadingCoeff=(mixedLeftLead p D).det*(mixedRightLead p D).det := by
  let N := mixedNormalized p D
  let c := (mixedLeftLead p D).det*(mixedRightLead p D).det
  let d := mixedDegreeExp D
  let W := (mixedTransformed p).det
  obtain ⟨hb,hc⟩ := mixedNormalized_det_regular p D hD
  have hN : Lead N.det 0 c := lead_of_coeff hb hc hne
  have ht : Lead (HahnSeries.single (-d) (1:ℂ)) (-d) 1 := by
    constructor <;> simp [orderTop_single]
  have he : HahnSeries.single (-d) (1:ℂ)*N.det=infinityExpansion W := by
    rw [show N.det=HahnSeries.single d (1:ℂ)*infinityExpansion W from mixedNormalized_factored p D]
    rw [←mul_assoc,HahnSeries.single_mul_single,neg_add_cancel,mul_one,HahnSeries.single_zero_one,one_mul]
  have hW := ht.mul hN
  rw [he,add_zero,one_mul] at hW
  have hW0 : W≠0 := fun h=>hW.ne_zero (by rw [h,map_zero])
  have h := infinityExpansion_lead W hW0
  have heord := h.1.symm.trans hW.1
  have hedeg : (W.natDegree:ℤ)=d := by
    have hh : -(W.natDegree:ℤ)= -d := by exact_mod_cast heord
    omega
  exact ⟨hedeg,h.2.symm.trans hW.2⟩

theorem mixedDegreeExp_eq {m n : ℕ} (D : Fin m ⊕ Fin n→ℕ) :
    mixedDegreeExp D =
      (∑ j : Fin m ⊕ Fin n,(D j:ℤ)) -
        (∑ i : Fin m,(i.val:ℤ)) - (∑ j : Fin n,(j.val:ℤ)) := by
  unfold mixedDegreeExp mixedRowExp mixedColExp
  simp only [Finset.sum_add_distrib,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.sum_const_zero,zero_add,add_zero]
  ring

/-- The row index of the coefficient matrix: high derivatives first, then low. -/
def mixedOrder (m n : ℕ) : (Fin m ⊕ Fin n) ≃ Fin (m+n) :=
  (Equiv.sumComm (Fin m) (Fin n)).trans
    ((finSumFinEquiv : (Fin n ⊕ Fin m) ≃ Fin (n+m)).trans (finCongr (Nat.add_comm n m)))

theorem mixedOrder_val {m n : ℕ} (i : Fin m ⊕ Fin n) :
    (mixedOrder m n i).val = Sum.elim (fun r : Fin m=>n+r.val) (fun r : Fin n=>r.val) i := by
  rcases i with i|i <;> simp [mixedOrder,Nat.add_comm]

def mixedUntransformed {m n : ℕ} (p : Fin m ⊕ Fin n→ℂ[X]) :
    Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ[X] :=
  Matrix.of fun i j=>((expDerivative (mixedRate j))^[ (mixedOrder m n i).val ]) (p j)

theorem mixedTransformed_eq_mul {m n : ℕ} (p : Fin m ⊕ Fin n→ℂ[X]) :
    mixedTransformed p = (Polynomial.C.mapMatrix (hermiteCoefficientMatrix m n))*mixedUntransformed p := by
  classical
  apply Matrix.ext
  intro i j
  have hD : (mixedRowOperator i).natDegree < m+n := hermiteRow_degrees m n i
  simp only [mixedTransformed,Matrix.of_apply,Matrix.mul_apply,RingHom.mapMatrix_apply,Matrix.map_apply]
  rw [operatorEval_apply_sum _ _ _ (m+n) hD,←Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (mixedOrder m n).symm
  intro k
  simp only [hermiteCoefficientMatrix,mixedUntransformed,Matrix.of_apply,mixedRowOperator]
  rw [←mixedOrder_val,Equiv.apply_symm_apply]

theorem mixedUntransformed_degree {m n : ℕ} (p : Fin m ⊕ Fin n→ℂ[X]) (D : Fin m ⊕ Fin n→ℕ)
    (hD : ∀ j,(p j).natDegree≤D j)
    (hne : (mixedLeftLead p D).det*(mixedRightLead p D).det≠0) :
    ((mixedUntransformed p).det.natDegree:ℤ)=mixedDegreeExp D := by
  have hh := mixedTransformed_leading p D hD hne
  rw [mixedTransformed_eq_mul,Matrix.det_mul,←RingHom.map_det,hermiteCoefficientMatrix_det,
    Polynomial.natDegree_C_mul (pow_ne_zero _ (by norm_num))] at hh
  exact hh.1

end
end LaguerreDiscriminant
