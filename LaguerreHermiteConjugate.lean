module
public import LaguerreHermiteDuality
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset Matrix
noncomputable section
set_option maxHeartbeats 1000000

theorem beta_split_of_injective {k n:ℕ} (d:Fin n→Fin (k+n)) (hd:Function.Injective d) :
    ∃ E:Fin k ⊕ Fin n ≃ Fin (k+n), ∀ i,E (Sum.inr i)=d i := by
  classical
  let P : Fin (k+n)→Prop := fun i=>i∈Set.range d
  let A := {i:Fin (k+n)//P i}
  let B := {i:Fin (k+n)//¬P i}
  let ea:Fin n≃A := Equiv.ofInjective d hd
  let es:A ⊕ B≃Fin (k+n) := Equiv.sumCompl P
  have hA : Fintype.card A=n := by simpa using (Fintype.card_congr ea).symm
  have hB : Fintype.card B=k := by
    have hh:=Fintype.card_congr es
    rw [Fintype.card_sum,Fintype.card_fin,hA] at hh
    omega
  let eb : Fin k≃B := Fintype.equivOfCardEq (by simpa using hB.symm)
  let E := ((Equiv.sumCongr eb ea).trans (Equiv.sumComm B A)).trans es
  refine ⟨E,?_⟩
  intro i
  rfl

/-- Reflection of the complement of a beta set is the standard abacus
representation of the conjugate partition, with optional zero padding. -/
theorem dualBetaDegrees_range {k n:ℕ} (E:Fin k ⊕ Fin n ≃ Fin (k+n)) :
    Set.range (dualBetaDegrees E) =
      {y | ∃ x:Fin (k+n), (∀ i:Fin n,(E (Sum.inr i))≠x) ∧ y=k+n-1-x.val} := by
  ext y
  constructor
  · rintro ⟨j,rfl⟩
    refine ⟨E (Sum.inl j),?_,rfl⟩
    intro i h
    have hh:=E.injective h
    cases hh
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨i,rfl⟩ := E.surjective x
    cases i with
    | inl i => exact ⟨i,rfl⟩
    | inr i => exact False.elim (hx i rfl)

theorem rectBeta_split (m n q:ℕ) :
    ∃ k:ℕ, ∃ E:Fin k ⊕ Fin (n+(n+q)) ≃ Fin (k+(n+(n+q))),
      directBetaDegrees E=rectBetaSequence (m+1) n q := by
  let N:=n+(n+q)
  let k:=2*(m+1+n+q+1)
  let d:Fin N→Fin (k+N) := fun i=>⟨rectBetaSequence (m+1) n q i,by
    unfold rectBetaSequence k N
    have hi:=i.isLt
    split_ifs <;> omega⟩
  have hd:Function.Injective d := by
    intro i j h
    apply rectBetaSequence_injective (m+1) n q
    exact congrArg Fin.val h
  obtain ⟨E,hE⟩:=beta_split_of_injective d hd
  refine ⟨k,E,?_⟩
  funext i
  exact congrArg Fin.val (hE i)

theorem nonzero_simple_reverse_affine {p q:ℂ[X]} {c a:ℂ}
    (hc:c≠0) (ha:a≠0) (h:p=Polynomial.C c*q.comp (Polynomial.C a*X))
    (hp:∀ z:ℂ,z≠0→p.IsRoot z→p.rootMultiplicity z=1) :
    ∀ z:ℂ,z≠0→q.IsRoot z→q.rootMultiplicity z=1 := by
  have hpn:p≠0 := by
    intro he
    have h1:=hp 1 one_ne_zero (by simp [he,Polynomial.IsRoot])
    simp [he] at h1
  have hqn:q≠0 := by
    intro he
    rw [he,Polynomial.zero_comp,mul_zero] at h
    exact hpn h
  intro z hz hr
  let x:=z/a
  have hx:x≠0 := div_ne_zero hz ha
  have hax:a*x=z := by unfold x;field_simp
  have hroot:p.IsRoot x := by
    rw [h,Polynomial.IsRoot,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_comp,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_X,hax]
    exact mul_eq_zero.mpr (Or.inr hr)
  have hm:=hp x hx hroot
  have hpos:0<q.rootMultiplicity z := (Polynomial.rootMultiplicity_pos hqn).mpr hr
  by_contra hnot
  have hgt:1<q.rootMultiplicity z := by omega
  have hzd: q.derivative.eval z=0 := ((Polynomial.one_lt_rootMultiplicity_iff_isRoot hqn).mp hgt).2
  have hpder:p.derivative.eval x=0 := by
    rw [h,Polynomial.derivative_C_mul,Polynomial.derivative_comp,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_mul,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,hax,hzd,mul_zero,mul_zero]
  have hlt:= (Polynomial.one_lt_rootMultiplicity_iff_isRoot hpn).mpr ⟨hroot,hpder⟩
  omega

/-- Both halves of Corollary 1.4: original rectangular one-sided quotient,
and the reflected complementary beta set representing its conjugate. -/
theorem rectangular_one_sided_and_conjugate (m n q:ℕ) (hn:0<n) :
    ∃ k:ℕ, ∃ E:Fin k ⊕ Fin (n+(n+q)) ≃ Fin (k+(n+(n+q))),
      directBetaDegrees E=rectBetaSequence (m+1) n q ∧
      (hermiteDegreeWronskian (directBetaDegrees E)).rootMultiplicity 0=q*(q+1)/2 ∧
      (∀ z:ℂ,z≠0→(hermiteDegreeWronskian (directBetaDegrees E)).IsRoot z→
         (hermiteDegreeWronskian (directBetaDegrees E)).rootMultiplicity z=1) ∧
      (∀ z:ℂ,z≠0→(hermiteDegreeWronskian (dualBetaDegrees E)).IsRoot z→
         (hermiteDegreeWronskian (dualBetaDegrees E)).rootMultiplicity z=1) := by
  obtain ⟨k,E,hE⟩:=rectBeta_split m n q
  have h0 : hermiteDegreeWronskian (directBetaDegrees E)=betaHermiteWronskian (m+1) n q := by
    rw [hE]
    rfl
  have hmain:=rectangular_one_sided_beta_Hermite m n q hn
  rw [←h0] at hmain
  obtain ⟨c,hc,he⟩:=hermite_beta_complement_duality E
  exact ⟨k,E,hE,hmain.1,hmain.2,nonzero_simple_reverse_affine hc Complex.I_ne_zero he hmain.2⟩

end
end LaguerreDiscriminant
