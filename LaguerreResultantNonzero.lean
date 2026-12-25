module
public import LaguerreResultantDegree
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Filter Finset
open scoped Topology
noncomputable section

/-- The parameter j=m+1 has only origin roots, and every one of them
splits into distinct branches. Thus the actual discriminant resultant
is not the zero polynomial, independently of nonzero-root simplicity. -/
theorem laguerreResultantBi_ne_zero (m n : ℕ) (hn : 0<n) :
    laguerreResultantBi m n≠0 := by
  classical
  have hgroups := actual_firstRegime_groups (m:=m) (n:=n) (j:=m+1) le_rfl
  obtain ⟨S,L,v,hL,hcard,hdvd,htot,hdata,hevent⟩ := hgroups
  obtain ⟨t,hroots,hinj⟩ := hevent.exists
  let I := Σ k, (S k : Type)
  let z : I→ℂ := fun i => t^(L/edgeWidth (m+1) n (i.1.val+1))*v i t
  let μ : ℂ := t^L-(m+1:ℕ)-n
  let p := laguerreT m n μ
  have hpdeg : p.natDegree=n*(m+1) := laguerreT_degree m n μ
  have hp : p≠0 := by
    intro h
    rw [h,Polynomial.natDegree_zero] at hpdeg
    have hh : 0<n*(m+1) := Nat.mul_pos hn (by omega)
    omega
  let A := Finset.univ.image z
  have hA : A.card=p.natDegree := by
    rw [Finset.card_image_of_injective _ hinj,Finset.card_univ,htot,hpdeg,mul_comm]
  have hAz : ∀ a∈A, p.eval a=0 := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact hroots i
  have hrootsEq : p.roots=A.val :=
    Polynomial.roots_eq_of_degree_le_card_of_ne_zero hAz (by rw [hA,Polynomial.degree_eq_natDegree hp]) hp
  have hsep : p.Separable := (Polynomial.nodup_roots_iff_of_splits hp (IsAlgClosed.splits p)).mp
    (by rw [hrootsEq]; exact A.nodup)
  have hres : derivativeResultant p≠0 := by
    unfold derivativeResultant
    have hh := Polynomial.resultant_ne_zero p p.derivative ((Polynomial.separable_def p).mp hsep)
    simpa [Polynomial.natDegree_derivative] using hh
  intro hzero
  have he := laguerreResultantBi_eval m n (t^L-(m+1:ℕ))
  rw [hzero,Polynomial.eval_zero] at he
  exact hres he.symm

end
end LaguerreDiscriminant
