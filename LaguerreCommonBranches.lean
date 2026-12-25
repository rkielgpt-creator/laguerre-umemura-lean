module
public import LaguerreBranchGroups
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Filter Finset
open scoped Topology
noncomputable section

theorem edgeWidth_sum {j n p : ℕ} (hpj : p ≤ j) (hpn : p ≤ n) :
    (∑ k∈range p,edgeWidth j n (k+1)) + vertexExponent j n p = j*n := by
  induction p with
  | zero => simp [vertexExponent]
  | succ p ih =>
    have hi := ih (by omega) (by omega)
    rw [sum_range_succ]
    have he := vertexExponent_diff (k:=p+1) (j:=j) (n:=n) (by omega) hpj hpn
    rw [Nat.add_sub_cancel] at he
    omega

theorem edgeWidth_sum_min (j n : ℕ) :
    (∑ k∈range (min j n),edgeWidth j n (k+1)) = j*n := by
  have h := edgeWidth_sum (j:=j) (n:=n) (p:=min j n) (min_le_left _ _) (min_le_right _ _)
  have h0 : vertexExponent j n (min j n)=0 := by
    unfold vertexExponent
    rcases le_total j n with h|h
    · simp [min_eq_left h]
    · simp [min_eq_right h]
  simpa [h0] using h

theorem edgeWidth_strict_anti {j n k l : ℕ} (hkl : k<l) (hlj : l ≤ j) (hln : l ≤ n) :
    edgeWidth j n l<edgeWidth j n k := by
  unfold edgeWidth
  omega

theorem commonParameter (j n : ℕ) :
    ∃ L : ℕ, 0<L ∧ ∀ k : Fin (min j n), edgeWidth j n (k.val+1)∣L := by
  refine ⟨(j+n+1).factorial,Nat.factorial_pos _,?_⟩
  intro k
  have hk := k.isLt
  have hkj : k.val+1 ≤ j := by omega
  have hkn : k.val+1 ≤ n := by omega
  apply Nat.dvd_factorial (edgeWidth_pos hkj hkn)
  unfold edgeWidth
  omega

theorem commonScale_injective {j n L : ℕ} (hL : 0<L)
    (hdvd : ∀ k : Fin (min j n), edgeWidth j n (k.val+1)∣L) :
    Function.Injective (fun k : Fin (min j n) => L/edgeWidth j n (k.val+1)) := by
  intro k l he
  change L/edgeWidth j n (k.val+1) = L/edgeWidth j n (l.val+1) at he
  have hk : 0<edgeWidth j n (k.val+1) := edgeWidth_pos (by have := k.isLt; omega) (by have := k.isLt;omega)
  have hl : 0<edgeWidth j n (l.val+1) := edgeWidth_pos (by have := l.isLt; omega) (by have := l.isLt;omega)
  have hmulK := Nat.div_mul_cancel (hdvd k)
  have hmulL := Nat.div_mul_cancel (hdvd l)
  have hkn : L/edgeWidth j n (k.val+1)≠0 := by
    intro hz
    rw [hz,zero_mul] at hmulK
    omega
  have hwidth : edgeWidth j n (k.val+1)=edgeWidth j n (l.val+1) := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hkn)
    rw [hmulK,he,hmulL]
  by_contra hne
  have hne' : k.val≠l.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hne' with h|h
  · have hh := edgeWidth_strict_anti (j:=j) (n:=n) (show k.val+1<l.val+1 by omega)
      (by have := l.isLt;omega) (by have := l.isLt;omega)
    omega
  · have hh := edgeWidth_strict_anti (j:=j) (n:=n) (show l.val+1<k.val+1 by omega)
      (by have := k.isLt;omega) (by have := k.isLt;omega)
    omega

theorem finite_scaled_branches_distinct {ι : Type*} [Finite ι] (u : ι→ℂ→ℂ) (q : ι→ℕ)
    (hcont : ∀ i, ContinuousAt (u i) 0) (hn : ∀ i,u i 0≠0)
    (hinj : ∀ i j, q i=q j → u i 0=u j 0 → i=j) :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), Function.Injective (fun i => t^(q i)*u i t) := by
  have hevent : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ i j : ι, i≠j → t^(q i)*u i t≠t^(q j)*u j t := by
    apply Filter.eventually_all.mpr
    intro i
    apply Filter.eventually_all.mpr
    intro j
    by_cases h : i=j
    · exact Filter.Eventually.of_forall (by simp [h])
    · rcases lt_trichotomy (q i) (q j) with hlt|he|hgt
      · exact (scaled_branches_eventually_distinct (u i) (u j) (q i) (q j) hlt (hcont i) (hcont j) (hn i)).mono
          (fun t ht _ => ht)
      · have hd : ContinuousAt (fun t => u i t-u j t) 0 := (hcont i).sub (hcont j)
        have hne : u i 0-u j 0≠0 := sub_ne_zero.mpr (fun h0 => h (hinj i j he h0))
        have hlocal : ∀ᶠ t in 𝓝[≠] (0:ℂ), u i t≠u j t :=
          ((hd.eventually_ne hne).mono (fun t ht => sub_ne_zero.mp ht)).filter_mono nhdsWithin_le_nhds
        filter_upwards [hlocal,self_mem_nhdsWithin] with t ht ht0 _
        intro hEq
        rw [he] at hEq
        exact ht (mul_left_cancel₀ (pow_ne_zero _ (by simpa using ht0)) hEq)
      · exact (scaled_branches_eventually_distinct (u j) (u i) (q j) (q i) hgt (hcont j) (hcont i) (hn j)).mono
          (fun t ht _ => Ne.symm ht)
  exact hevent.mono (by intro t ht i j he; by_contra hn; exact ht i j hn he)
end
end LaguerreDiscriminant
