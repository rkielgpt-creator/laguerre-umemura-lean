module
public import LaguerreHermiteConjugate
@[expose] public section
namespace LaguerreDiscriminant
open Finset
noncomputable section
set_option maxHeartbeats 1000000

def betaCountBelow {r N:ℕ} (f:Fin r→Fin N) (x:Fin N) : ℕ :=
    (Finset.univ.filter (fun i=>f i<x)).card

theorem beta_count_before_index {r N:ℕ} (f:Fin r→Fin N) (hf:StrictMono f) (i:Fin r) :
    betaCountBelow f (f i)=i.val := by
  unfold betaCountBelow
  have he : Finset.univ.filter (fun j=>f j<f i)=Finset.Iio i := by
    ext j
    simp [hf.lt_iff_lt]
  rw [he,Fin.card_Iio]

theorem beta_count_below_iff {r N:ℕ} (f:Fin r→Fin N) (hf:StrictMono f) (x:Fin N) (i:Fin r) :
    i.val<betaCountBelow f x ↔ f i<x := by
  unfold betaCountBelow
  constructor
  · intro h
    by_contra hnot
    have hsub : Finset.univ.filter (fun j=>f j<x) ⊆ Finset.Iio i := by
      intro j hj
      have hJ: f j<x := (Finset.mem_filter.mp hj).2
      exact Finset.mem_Iio.mpr (hf.lt_iff_lt.mp (lt_of_lt_of_le hJ (le_of_not_gt hnot)))
    have hh:=Finset.card_le_card hsub
    rw [Fin.card_Iio] at hh
    omega
  · intro h
    have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun j=>f j<x) := by
      intro j hj
      have hJ : j ≤ i := Finset.mem_Iic.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_le_of_lt (hf.monotone hJ) h⟩
    have hh:=Finset.card_le_card hsub
    rw [Fin.card_Iic] at hh
    omega

theorem beta_count_total {k n:ℕ} (E:Fin k ⊕ Fin n ≃ Fin (k+n)) (x:Fin (k+n)) :
    betaCountBelow (fun j=>E (Sum.inl j)) x+
      betaCountBelow (fun i=>E (Sum.inr i)) x=x.val := by
  unfold betaCountBelow
  rw [Finset.card_filter,Finset.card_filter,←Fintype.sum_sum_type (fun v:Fin k ⊕ Fin n=>if E v<x then (1:ℕ) else 0)]
  rw [Fintype.sum_equiv E (fun v=>if E v<x then (1:ℕ) else 0) (fun v=>if v<x then (1:ℕ) else 0) (fun v=>rfl)]
  rw [←Finset.card_filter]
  have h : Finset.univ.filter (fun v:Fin (k+n)=>v<x)=Finset.Iio x := by ext v;simp
  rw [h,Fin.card_Iio]

/-- Ferrers conjugacy in increasing beta order. If the original degrees
and the omitted degrees are each indexed increasingly, subtracting
their ranks from the original and reflected-complement degrees gives
partitions whose row/column incidence is transposed. -/
theorem beta_complement_Ferrers {k n:ℕ} (E:Fin k ⊕ Fin n ≃ Fin (k+n))
    (hg:StrictMono (fun j:Fin k=>E (Sum.inl j)))
    (hf:StrictMono (fun i:Fin n=>E (Sum.inr i))) (i:Fin n) (j:Fin k) :
    j.val<directBetaDegrees E i-i.val ↔
      i.rev.val<dualBetaDegrees E j-j.rev.val := by
  let f:Fin n→Fin (k+n):=fun i=>E (Sum.inr i)
  let g:Fin k→Fin (k+n):=fun j=>E (Sum.inl j)
  have hcF:=beta_count_before_index f hf i
  have hcG:=beta_count_before_index g hg j
  have htF:=beta_count_total E (f i)
  have htG:=beta_count_total E (g j)
  change betaCountBelow g (f i)+betaCountBelow f (f i)=(f i).val at htF
  change betaCountBelow g (g j)+betaCountBelow f (g j)=(g j).val at htG
  have hx : (f i).val-i.val=betaCountBelow g (f i) := by omega
  have hy : ((k+n)-1-(g j).val)-j.rev.val=n-betaCountBelow f (g j) := by
    have hrev:=Fin.val_rev j
    have hlt:=j.isLt
    have hgl:= (g j).isLt
    have hbound : betaCountBelow f (g j)≤n :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
    omega
  rw [directBetaDegrees,dualBetaDegrees]
  change j.val < (f i).val-i.val ↔ i.rev.val < ((k+n)-1-(g j).val)-j.rev.val
  rw [hx,hy,beta_count_below_iff g hg (f i) j]
  have hrev:=Fin.val_rev i
  have hit:=i.isLt
  have hbound : betaCountBelow f (g j)≤n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hh : i.rev.val<n-betaCountBelow f (g j) ↔ ¬i.val<betaCountBelow f (g j) := by omega
  rw [hh,beta_count_below_iff f hf (g j) i]
  have hneq : f i≠g j := by intro h;have hh:=E.injective h;cases hh
  exact ⟨fun h=>not_lt_of_ge h.le,fun h=>lt_of_le_of_ne (le_of_not_gt h) hneq.symm⟩

theorem fin_sort_permutation {r N:ℕ} (f:Fin r→Fin N) (hf:Function.Injective f) :
    ∃ e:Equiv.Perm (Fin r),StrictMono (fun i=>f (e i)) := by
  classical
  let S:=Finset.univ.image f
  have hS:S.card=r := by unfold S;rw [Finset.card_image_of_injective _ hf];simp
  let g:Fin r→S := fun i=>⟨f i,Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩⟩
  have hg:Function.Bijective g := by
    constructor
    · intro i j h
      apply hf
      exact congrArg Subtype.val h
    · intro x
      obtain ⟨i,_,hi⟩:=Finset.mem_image.mp x.property
      exact ⟨i,Subtype.ext hi⟩
  let T:Fin r≃S := Equiv.ofBijective g hg
  let O := S.orderIsoOfFin hS
  let e:=O.toEquiv.trans T.symm
  refine ⟨e,?_⟩
  have h (i:Fin r): f (e i)=(O i : Fin N) := by
    have hh:=T.apply_symm_apply (O i)
    exact congrArg Subtype.val hh
  intro i j hij
  change f (e i) < f (e j)
  rw [h i,h j]
  exact O.strictMono hij

/-- Both halves of the paper's Corollary 1.4, with ordered beta sets and
the actual Ferrers conjugacy relation included in the statement. -/
theorem rectangular_one_sided_Hermite_and_conjugate_sorted (m n q:ℕ) (hn:0<n) :
    ∃ k:ℕ, ∃ E:Fin k ⊕ Fin (n+(n+q)) ≃ Fin (k+(n+(n+q))),
      (∃ e:Equiv.Perm (Fin (n+(n+q))), directBetaDegrees E=fun i=>rectBetaSequence (m+1) n q (e i)) ∧
      StrictMono (fun j:Fin k=>E (Sum.inl j)) ∧
      StrictMono (fun i:Fin (n+(n+q))=>E (Sum.inr i)) ∧
      (∀ i:Fin (n+(n+q)),∀ j:Fin k,j.val < directBetaDegrees E i-i.val ↔
        i.rev.val < dualBetaDegrees E j-j.rev.val) ∧
      (hermiteDegreeWronskian (directBetaDegrees E)).rootMultiplicity 0=q*(q+1)/2 ∧
      (∀ z:ℂ,z≠0→(hermiteDegreeWronskian (directBetaDegrees E)).IsRoot z→
         (hermiteDegreeWronskian (directBetaDegrees E)).rootMultiplicity z=1) ∧
      (∀ z:ℂ,z≠0→(hermiteDegreeWronskian (dualBetaDegrees E)).IsRoot z→
         (hermiteDegreeWronskian (dualBetaDegrees E)).rootMultiplicity z=1) := by
  obtain ⟨k,E,hE⟩:=rectBeta_split m n q
  have hginj : Function.Injective (fun j:Fin k=>E (Sum.inl j)) := fun _ _ h=>Sum.inl.inj (E.injective h)
  have hfinj : Function.Injective (fun i:Fin (n+(n+q))=>E (Sum.inr i)) := fun _ _ h=>Sum.inr.inj (E.injective h)
  obtain ⟨g,hg⟩:=fin_sort_permutation _ hginj
  obtain ⟨f,hf⟩:=fin_sort_permutation _ hfinj
  let E' := (Equiv.sumCongr g f).trans E
  have hD : directBetaDegrees E'=fun i=>rectBetaSequence (m+1) n q (f i) := by
    funext i
    change directBetaDegrees E (f i)=_
    rw [hE]
  have hg' : StrictMono (fun j:Fin k=>E' (Sum.inl j)) := hg
  have hf' : StrictMono (fun i:Fin (n+(n+q))=>E' (Sum.inr i)) := hf
  have h0 : hermiteDegreeWronskian (directBetaDegrees E')=
      (wronskianMatrix fun i=>probabilistsHermite (rectBetaSequence (m+1) n q (f i))).det := by
    rw [hD]
    rfl
  have hmain:=rectangular_beta_any_order m n q hn f
  dsimp only at hmain
  rw [←h0] at hmain
  obtain ⟨c,hc,he⟩:=hermite_beta_complement_duality E'
  exact ⟨k,E',⟨f,hD⟩,hg',hf',beta_complement_Ferrers E' hg' hf',hmain.1,hmain.2,
    nonzero_simple_reverse_affine hc Complex.I_ne_zero he hmain.2⟩

end
end LaguerreDiscriminant
