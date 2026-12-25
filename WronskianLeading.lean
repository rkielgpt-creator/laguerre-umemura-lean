module
public import LaurentInfinity
public import Mathlib.LinearAlgebra.Vandermonde
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial HahnSeries PainleveV Matrix Finset
noncomputable section

def Regular : Subring LS where
  carrier := {x | Bound x 0}
  zero_mem' := by change Bound 0 0; unfold Bound; simp
  one_mem' := by change Bound 1 0; unfold Bound; simp
  add_mem' := Bound.add
  neg_mem' := Bound.neg
  mul_mem' := by intro a b ha hb; simpa using ha.mul hb

theorem regular_mul_coeff_zero {f g : LS} (hf : Bound f 0) (hg : Bound g 0) :
    (f*g).coeff 0=f.coeff 0*g.coeff 0 := by
  by_cases hz : f.coeff 0=0
  · have hf' : Bound f 1 := by
      apply bound_of_coeff
      intro i hi
      by_cases hh : i=0
      · simpa [hh] using hz
      · exact bound_coeff hf (by omega)
    rw [bound_coeff (hf'.mul hg) (by omega : (0:ℤ)<1+0),hz,zero_mul]
  · by_cases hz' : g.coeff 0=0
    · have hg' : Bound g 1 := by
        apply bound_of_coeff
        intro i hi
        by_cases hh : i=0
        · simpa [hh] using hz'
        · exact bound_coeff hg (by omega)
      rw [bound_coeff (hf.mul hg') (by omega : (0:ℤ)<0+1),hz',mul_zero]
    · have hl := (lead_of_coeff hf rfl hz).mul (lead_of_coeff hg rfl hz')
      simpa using hl.coeff

def constantTerm : Regular →+* ℂ where
  toFun f := f.val.coeff 0
  map_zero' := by simp
  map_one' := by simp
  map_add' f g := by rfl
  map_mul' f g := regular_mul_coeff_zero f.property g.property

def normalizedDerivative (p : ℂ[X]) (D i : ℕ) : LS :=
    HahnSeries.single ((D:ℤ)-i) (1:ℂ) * infinityExpansion ((Polynomial.derivative^[i]) p)

theorem normalizedDerivative_bound (p : ℂ[X]) {D : ℕ}
    (hd : p.natDegree≤D) (i : ℕ) : Bound (normalizedDerivative p D i) 0 := by
  apply bound_of_coeff
  intro j hj
  unfold normalizedDerivative
  rw [HahnSeries.coeff_single_mul,one_mul,infinityExpansion_coeff]
  by_cases ht : j-((D:ℤ)-i)≤0
  · rw [if_pos ht,Polynomial.coeff_iterate_derivative]
    have hh : D< (-(j-((D:ℤ)-i))).toNat+i := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hd.trans_lt hh),smul_zero]
  · simp [ht]

theorem normalizedDerivative_coeff (p : ℂ[X]) (D i : ℕ) :
    (normalizedDerivative p D i).coeff 0=(D.descFactorial i:ℂ)*p.coeff D := by
  unfold normalizedDerivative
  rw [HahnSeries.coeff_single_mul,one_mul,infinityExpansion_coeff]
  by_cases hi : i≤D
  · rw [if_pos (by omega)]
    rw [Polynomial.coeff_iterate_derivative]
    have he : (-(0-((D:ℤ)-i))).toNat+i=D := by omega
    rw [he,nsmul_eq_mul]
  · rw [if_neg (by omega),Nat.descFactorial_of_lt (by omega : D < i),Nat.cast_zero,zero_mul]

theorem prod_single_one {α : Type*} (s : Finset α) (f : α→ℤ) :
    (∏ i∈s, (HahnSeries.single (f i) 1:LS))=HahnSeries.single (∑ i∈s,f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha,ih,HahnSeries.single_mul_single,mul_one]

/-- A general leading coefficient for the normalized Wronskian determinant:
the determinant of its regularized Laurent matrix is evaluated at t=0. -/
theorem normalized_det_constant {n : ℕ} (p : Fin n→ℂ[X]) (D : Fin n→ℕ)
    (hd : ∀ j, (p j).natDegree≤D j) :
    let N : Matrix (Fin n) (Fin n) LS := Matrix.of fun i j => normalizedDerivative (p j) (D j) i.val
    Bound N.det 0 ∧
      N.det.coeff 0 = (Matrix.of fun i j : Fin n => ((D j).descFactorial i.val:ℂ)*(p j).coeff (D j)).det := by
  dsimp
  let M : Matrix (Fin n) (Fin n) Regular :=
    fun i j => ⟨normalizedDerivative (p j) (D j) i.val,normalizedDerivative_bound (p j) (hd j) i.val⟩
  have he : M.det.val = (Matrix.of fun i j : Fin n => normalizedDerivative (p j) (D j) i.val).det := by
    change Regular.subtype M.det = _
    rw [RingHom.map_det]
    rfl
  constructor
  · exact he ▸ M.det.property
  · rw [←he]
    change constantTerm M.det=_
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact normalizedDerivative_coeff (p j) (D j) i.val

/-- A finite Wronskian of a sequence of ordinary complex polynomials. -/
def wronskianMatrix {n : ℕ} (p : Fin n→ℂ[X]) : Matrix (Fin n) (Fin n) ℂ[X] :=
    Matrix.of fun i j => (Polynomial.derivative^[i.val]) (p j)

theorem normalized_det_factored {n : ℕ} (p : Fin n→ℂ[X]) (D : Fin n→ℕ) :
    (Matrix.of fun i j : Fin n => normalizedDerivative (p j) (D j) i.val).det =
      HahnSeries.single ((∑ j : Fin n,(D j:ℤ))-(∑ i : Fin n,(i.val:ℤ))) (1:ℂ) *
      infinityExpansion (wronskianMatrix p).det := by
  let L : Matrix (Fin n) (Fin n) LS := diagonal fun i => HahnSeries.single (-(i.val:ℤ)) 1
  let R : Matrix (Fin n) (Fin n) LS := diagonal fun j => HahnSeries.single (D j:ℤ) 1
  let M : Matrix (Fin n) (Fin n) LS := infinityExpansion.mapMatrix (wronskianMatrix p)
  have he : (Matrix.of fun i j : Fin n => normalizedDerivative (p j) (D j) i.val)= L*M*R := by
    apply Matrix.ext
    intro i j
    simp only [L,R,Matrix.mul_diagonal,Matrix.diagonal_mul,M,RingHom.mapMatrix_apply,Matrix.map_apply,wronskianMatrix,Matrix.of_apply,normalizedDerivative]
    rw [mul_right_comm,HahnSeries.single_mul_single,mul_one]
    rw [show -(i.val:ℤ)+(D j:ℤ)=(D j:ℤ)-i.val by ring]
  rw [he,Matrix.det_mul,Matrix.det_mul]
  have hL : L.det=HahnSeries.single (-(∑ i:Fin n,(i.val:ℤ))) (1:ℂ) := by
    change (diagonal (fun i : Fin n => HahnSeries.single (-(i.val:ℤ)) (1:ℂ))).det = _
    rw [Matrix.det_diagonal,prod_single_one,Finset.sum_neg_distrib]
  have hR : R.det=HahnSeries.single (∑ j:Fin n,(D j:ℤ)) (1:ℂ) := by
    change (diagonal (fun j : Fin n => HahnSeries.single (D j:ℤ) (1:ℂ))).det = _
    rw [Matrix.det_diagonal,prod_single_one]
  rw [hL,hR,show M.det=infinityExpansion (wronskianMatrix p).det by
    rw [RingHom.map_det]]
  rw [mul_right_comm,HahnSeries.single_mul_single,mul_one]
  rw [show -(∑ i:Fin n,(i.val:ℤ))+(∑ j:Fin n,(D j:ℤ))=(∑ j:Fin n,(D j:ℤ))-(∑ i:Fin n,(i.val:ℤ)) by ring]

theorem leading_wronskian_of_nonzero_matrix {n : ℕ} (p : Fin n→ℂ[X]) (D : Fin n→ℕ)
    (hd : ∀ j, (p j).natDegree≤D j)
    (hne : (Matrix.of fun i j : Fin n => ((D j).descFactorial i.val:ℂ)*(p j).coeff (D j)).det≠0) :
    ((wronskianMatrix p).det.natDegree:ℤ)=
      (∑ j:Fin n,(D j:ℤ))-(∑ i:Fin n,(i.val:ℤ)) ∧
    (wronskianMatrix p).det.leadingCoeff=
      (Matrix.of fun i j : Fin n => ((D j).descFactorial i.val:ℂ)*(p j).coeff (D j)).det := by
  let N : Matrix (Fin n) (Fin n) LS := Matrix.of fun i j => normalizedDerivative (p j) (D j) i.val
  let c := (Matrix.of fun i j : Fin n => ((D j).descFactorial i.val:ℂ)*(p j).coeff (D j)).det
  let d : ℤ := (∑ j:Fin n,(D j:ℤ))-(∑ i:Fin n,(i.val:ℤ))
  let W := (wronskianMatrix p).det
  obtain ⟨hb,hc⟩ := normalized_det_constant p D hd
  have hN : Lead N.det 0 c := lead_of_coeff hb hc hne
  have ht : Lead (HahnSeries.single (-d) (1:ℂ)) (-d) 1 := by
    constructor <;> simp [orderTop_single]
  have he : HahnSeries.single (-d) (1:ℂ)*N.det=infinityExpansion W := by
    rw [show N.det=HahnSeries.single d (1:ℂ)*infinityExpansion W from normalized_det_factored p D]
    rw [←mul_assoc,HahnSeries.single_mul_single,neg_add_cancel,mul_one,HahnSeries.single_zero_one,one_mul]
  have hW := ht.mul hN
  rw [he,add_zero,one_mul] at hW
  have hW0 : W≠0 := fun h => hW.ne_zero (by rw [h,map_zero])
  have h := infinityExpansion_lead W hW0
  have heord := h.1.symm.trans hW.1
  have hedeg : (W.natDegree:ℤ)=d := by
    have hh : -(W.natDegree:ℤ)= -d := by exact_mod_cast heord
    omega
  exact ⟨hedeg,h.2.symm.trans hW.2⟩

theorem falling_det_vandermonde {n : ℕ} (D : Fin n→ℕ) :
    (Matrix.of fun i j : Fin n => ((D j).descFactorial i.val:ℂ)).det=
      (Matrix.vandermonde fun j : Fin n => (D j:ℂ)).det := by
  have h := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun j : Fin n => (D j:ℂ)) (fun i : Fin n => descPochhammer ℂ i.val)
    (fun i => descPochhammer_natDegree ℂ i.val) (fun i => monic_descPochhammer ℂ i.val)
  rw [h,← Matrix.det_transpose]
  congr 1
  ext i j
  simp [Matrix.of_apply,Matrix.transpose_apply,descPochhammer_eval_eq_descFactorial]

theorem scaled_falling_det {n : ℕ} (D : Fin n→ℕ) (c : Fin n→ℂ) :
    (Matrix.of fun i j : Fin n => ((D j).descFactorial i.val:ℂ)*c j).det =
      (Matrix.vandermonde fun j : Fin n => (D j:ℂ)).det * ∏ j,c j := by
  have h : (Matrix.of fun i j : Fin n => ((D j).descFactorial i.val:ℂ)*c j) =
      (Matrix.of fun i j : Fin n => ((D j).descFactorial i.val:ℂ)) * diagonal c := by
    apply Matrix.ext
    intro i j
    simp [Matrix.mul_diagonal]
  rw [h,Matrix.det_mul,Matrix.det_diagonal,falling_det_vandermonde]

theorem consecutive_vandermonde {n : ℕ} (m : ℕ) :
    (Matrix.vandermonde fun j : Fin n => ((m+j.val+1:ℕ):ℂ)).det=
      ∏ j : Fin n, (j.val.factorial:ℂ) := by
  have h : (fun j : Fin n => ((m+j.val+1:ℕ):ℂ)) =
      (fun j : Fin n => (j.val:ℂ)+(m+1:ℂ)) := by
    funext j
    push_cast
    ring
  rw [h,Matrix.det_vandermonde_add]
  cases n with
  | zero => simp
  | succ n =>
    rw [Matrix.det_vandermonde_id_eq_superFactorial]
    norm_cast
    rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => j.factorial) (n+1)]
    exact (Nat.prod_range_succ_factorial n).symm

/-- Degree and leading coefficient of the published consecutive Laguerre
Wronskian, equation (1.2) in factored form. -/
theorem rectangularWronskian_degree_lead (m n : ℕ) (α : ℂ) :
    (rectangularWronskian m n α).natDegree=n*(m+1) ∧
    (rectangularWronskian m n α).leadingCoeff=
      (∏ j : Fin n, (j.val.factorial:ℂ))*
      (∏ j : Fin n, (-1:ℂ)^(m+j.val+1)/((m+j.val+1).factorial:ℂ)) := by
  let p : Fin n→ℂ[X] := fun j => laguerre (m+j.val+1) α
  let D : Fin n→ℕ := fun j => m+j.val+1
  have hd : ∀ j, (p j).natDegree≤D j := fun j => (laguerre_natDegree _ _).le
  have hc : ∀ j, (p j).coeff (D j)=(-1:ℂ)^(D j)/((D j).factorial:ℂ) :=
    fun j => coeff_laguerre_top _ _
  have hdet := scaled_falling_det D (fun j => (p j).coeff (D j))
  have hV : (Matrix.vandermonde fun j : Fin n => (D j:ℂ)).det≠0 := by
    apply Matrix.det_vandermonde_ne_zero_iff.mpr
    intro i j hij
    apply Fin.ext
    dsimp [D] at hij
    norm_cast at hij
    omega
  have hcoeff : (∏ j : Fin n,(p j).coeff (D j))≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    rw [hc]
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by exact_mod_cast Nat.factorial_ne_zero (D j))
  have hne : (Matrix.of fun i j : Fin n => ((D j).descFactorial i.val:ℂ)*(p j).coeff (D j)).det≠0 := by
    rw [hdet]
    exact mul_ne_zero hV hcoeff
  obtain ⟨hdeg,hlead⟩ := leading_wronskian_of_nonzero_matrix p D hd hne
  have hdiff : (∑ j:Fin n,(D j:ℤ))-(∑ i:Fin n,(i.val:ℤ))=(n:ℤ)*(m+1) := by
    simp only [D,Nat.cast_add,Nat.cast_one,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  rw [hdiff] at hdeg
  constructor
  · exact_mod_cast hdeg
  · change (wronskianMatrix p).det.leadingCoeff=_
    rw [hlead,hdet,show (Matrix.vandermonde fun j : Fin n => (D j:ℂ)).det=
      ∏ j:Fin n,(j.val.factorial:ℂ) from consecutive_vandermonde m]
    simp only [hc,D]

theorem degree_offsets_sum (m n : ℕ) :
    (∑ j : Fin n, (m+j.val+1))=n*(2*m+n+1)/2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => m+j+1) n]
  have hh : 2*(∑ j ∈ range n, (m+j+1))=n*(2*m+n+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      nlinarith
  rw [←hh]
  omega

/-- Exact sign and factorial normalization in equation (1.2). -/
theorem rectangularWronskian_leadingCoeff_formula (m n : ℕ) (α : ℂ) :
    (rectangularWronskian m n α).leadingCoeff =
      (-1:ℂ)^(n*(2*m+n+1)/2) *
        ∏ j : Fin n, (j.val.factorial:ℂ)/((m+j.val+1).factorial:ℂ) := by
  rw [(rectangularWronskian_degree_lead m n α).2,Finset.prod_div_distrib,
      Finset.prod_pow_eq_pow_sum,degree_offsets_sum,Finset.prod_div_distrib]
  ring

end
end LaguerreDiscriminant
