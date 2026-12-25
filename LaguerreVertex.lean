module
public import LaguerreBinet
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

variable {m n j : ℕ}

def smallCount (j : ℕ) (q : ExponentList n (m+n)) :=
  (Finset.univ.filter fun i : Fin n => (q.val i).val<j).card

def xExponent (q : ExponentList n (m+n)) :=
  (∑ i:Fin n,(q.val i).val)-∑ i:Fin n,i.val

def vertexExponent (j n r : ℕ) := (j-r)*(n-r)

theorem smallCount_threshold (q : ExponentList n (m+n)) (j : ℕ) (i : Fin n) :
    (q.val i).val<j ↔ i.val<smallCount j q := by
  have hmono : Monotone (fun k : Fin n => (q.val k).val) := fun a b h => q.property.monotone h
  exact (Tuple.lt_card_lt_iff_apply_lt_of_monotone (j:=i) (f:=fun k => (q.val k).val) (a:=j) hmono).symm

theorem smallCount_le (q : ExponentList n (m+n)) (j : ℕ) : smallCount j q≤n ∧ smallCount j q≤j := by
  have hn : smallCount j q≤n := by
    unfold smallCount
    simpa using Finset.card_filter_le (s:=Finset.univ) (p:=fun i : Fin n => (q.val i).val<j)
  refine ⟨hn,?_⟩
  by_contra h
  have hj : j<n := by omega
  let i : Fin n := ⟨j,hj⟩
  have hh := (smallCount_threshold q j i).mpr (by dsimp [i];omega)
  have hle := strictMono_fin_le q.val q.property i
  dsimp [i] at *
  omega

def minimalList {r : ℕ} (hrn : r≤n) (hrj : r≤j) (hj : j≤m+1) : ExponentList n (m+n) :=
  ⟨fun i => ⟨minExponent j r i.val, by
    have hh := minExponent_pascal_admissible (r:=r) hj i.val
    have hi := i.isLt
    omega⟩,
   by
     intro a b hab
     change minExponent j r a.val<minExponent j r b.val
     have hstep : StrictMono (minExponent j r) := strictMono_nat_of_lt_succ (minExponent_strict j r hrj)
     exact hstep hab⟩

theorem minimalList_count {r : ℕ} (hrn : r≤n) (hrj : r≤j) (hj : j≤m+1) :
    smallCount j (minimalList hrn hrj hj)=r := by
  let q := minimalList hrn hrj hj
  have he (i : Fin n) : i.val<smallCount j q ↔ i.val<r :=
    (smallCount_threshold q j i).symm.trans (minExponent_threshold j r i.val hrj)
  have hn := (smallCount_le q j).1
  change smallCount j q=r
  by_contra h
  by_cases hlt : smallCount j q<r
  · let i : Fin n := ⟨smallCount j q,by omega⟩
    have hh := he i
    change smallCount j q<smallCount j q ↔ smallCount j q<r at hh
    omega
  · let i : Fin n := ⟨r,by omega⟩
    have hh := he i
    change r<smallCount j q ↔ r<r at hh
    omega

theorem minList_sum {r : ℕ} (hrn : r≤n) (hrj : r≤j) (hj : j≤m+1) :
    ∑ i:Fin n, ((minimalList hrn hrj hj).val i).val =
      (∑ i:Fin n,i.val)+vertexExponent j n r := by
  change (∑ i:Fin n,minExponent j r i.val)=_
  rw [Fin.sum_univ_eq_sum_range (minExponent j r),Fin.sum_univ_eq_sum_range (fun x : ℕ => x)]
  have h := minExponent_newton_vertex hrn hrj
  have hs := sum_index_rat n
  rw [←hs] at h
  have hh : (∑ i∈range n,(minExponent j r i:ℚ))=
      (∑ i∈range n,(i:ℚ))+((j-r:ℕ):ℚ)*((n-r:ℕ):ℚ) := by
    rw [Nat.cast_sub hrn,Nat.cast_sub hrj]
    linarith
  unfold vertexExponent
  apply Nat.cast_injective (R:=ℚ)
  push_cast
  exact hh

theorem minimum_pointwise (q : ExponentList n (m+n)) (j : ℕ) :
    ∀ i:Fin n,minExponent j (smallCount j q) i.val≤(q.val i).val := by
  let f : ℕ→ℕ := fun k => if hk : k<n then (q.val ⟨k,hk⟩).val else 0
  have hinc : ∀ i,i+1<n → f i<f (i+1) := by
    intro k hk
    simp only [f,dif_pos hk,dif_pos (show k<n by omega)]
    exact q.property (show (⟨k,by omega⟩:Fin n)<⟨k+1,hk⟩ from Nat.lt_succ_self k)
  have ht : ∀ i<n, f i<j ↔ i<smallCount j q := by
    intro i hi
    rw [show f i=(q.val ⟨i,hi⟩).val by simp [f,hi]]
    exact smallCount_threshold q j ⟨i,hi⟩
  intro i
  have hh := minExponent_le f n j (smallCount j q) hinc ht i.val i.isLt
  simpa [f,i.isLt] using hh

theorem exponent_ge_vertex (q : ExponentList n (m+n)) (hj : j≤m+1) :
    vertexExponent j n (smallCount j q)≤xExponent q := by
  obtain ⟨hrn,hrj⟩ := smallCount_le q j
  have hsum := minList_sum hrn hrj hj
  have hmin : (∑ i:Fin n,((minimalList hrn hrj hj).val i).val)≤∑ i:Fin n,(q.val i).val := by
    apply Finset.sum_le_sum
    intro i _
    exact minimum_pointwise q j i
  rw [hsum] at hmin
  unfold xExponent
  omega

theorem exponent_eq_unique (q : ExponentList n (m+n)) (hj : j≤m+1)
    (he : xExponent q=vertexExponent j n (smallCount j q)) :
    q=minimalList (smallCount_le q j).1 (smallCount_le q j).2 hj := by
  obtain ⟨hrn,hrj⟩ := smallCount_le q j
  have hsum := minList_sum hrn hrj hj
  have hle : (∑ i:Fin n,i.val)≤∑ i:Fin n,(q.val i).val :=
    Finset.sum_le_sum (fun i _ => strictMono_fin_le q.val q.property i)
  unfold xExponent at he
  have heq : (∑ i:Fin n,((minimalList hrn hrj hj).val i).val)=∑ i:Fin n,(q.val i).val := by
    rw [hsum]
    omega
  have hh := (Finset.sum_eq_sum_iff_of_le (fun i _ => minimum_pointwise q j i)).mp heq
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact (hh i (Finset.mem_univ i)).symm

theorem vertexExponent_strict {s r : ℕ} (hsr : s<r) (hrn : r≤n) (hrj : r≤j) :
    vertexExponent j n r<vertexExponent j n s := by
  unfold vertexExponent
  have h1 : j-r<j-s := by omega
  have h2 : n-r≤n-s := by omega
  have hp : 0<n-s := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ h2) (Nat.mul_lt_mul_of_pos_right h1 hp)

end
end LaguerreDiscriminant
