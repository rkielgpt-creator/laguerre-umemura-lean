module
public import LaguerreMixedHermite
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

/-- A beta sequence for a one-sided rectangular two-quotient. Runner 1
has n+k packed beads; runner 0 has n consecutive beads displaced M steps.
The order is runner 1 followed by runner 0, not the increasing beta order;
the associated Wronskian therefore has the same roots as the partition
Wronskian in increasing order. -/
def rectBetaSequence (M n k:ℕ) (i:Fin (n+(n+k))) : ℕ :=
    if i.val<n+k then 2*i.val+1 else 2*(M+(i.val-(n+k)))

theorem rectBetaSequence_injective (M n k:ℕ) : Function.Injective (rectBetaSequence M n k) := by
  intro i j h
  apply Fin.ext
  unfold rectBetaSequence at h
  split_ifs at h with hi hj hj <;> omega

def betaRunner (M n k e:ℕ) : Finset ℕ :=
    ((Finset.univ.image (rectBetaSequence M n k)).filter (fun d=>d%2=e)).image (fun d=>d/2)

theorem rectBeta_runner_zero (M n k:ℕ) :
    betaRunner M n k 0=(Finset.range n).image (fun j=>M+j) := by
  classical
  ext b
  simp only [betaRunner,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨d,⟨⟨i,rfl⟩,hpar⟩,he⟩
    unfold rectBetaSequence at hpar he
    split_ifs at hpar he with hi
    · omega
    · refine ⟨i.val-(n+k),Finset.mem_range.mpr (by have:=i.isLt;omega),?_⟩
      omega
  · rintro ⟨j,hj,rfl⟩
    let i : Fin (n+(n+k)):=⟨n+k+j,by have:=Finset.mem_range.mp hj;omega⟩
    refine ⟨rectBetaSequence M n k i,⟨⟨i,rfl⟩,?_⟩,?_⟩
    all_goals simp [rectBetaSequence,i,show ¬n+k+j<n+k by omega] <;> omega

theorem rectBeta_runner_one (M n k:ℕ) :
    betaRunner M n k 1=Finset.range (n+k) := by
  classical
  ext b
  simp only [betaRunner,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_range]
  constructor
  · rintro ⟨d,⟨⟨i,rfl⟩,hpar⟩,he⟩
    unfold rectBetaSequence at hpar he
    split_ifs at hpar he with hi <;> omega
  · intro hb
    let i:Fin (n+(n+k)):=⟨b,by omega⟩
    refine ⟨rectBetaSequence M n k i,⟨⟨i,rfl⟩,?_⟩,?_⟩
    all_goals simp [rectBetaSequence,i,hb] <;> omega

/-- After both runner beta sets are packed, their sorted union consists of
the integers 0,...,2n−1 followed by the k odd degrees 2n+1,2n+3,... .
Subtracting the increasing ranks from these degrees gives the ascending
staircase parts and zero padding. -/
def packedBetaDegree (n k:ℕ) (i:Fin (2*n+k)) : ℕ :=
    if i.val < 2*n then i.val else 2*n+2*(i.val-2*n)+1

theorem packedBetaDegree_strictMono (n k:ℕ) : StrictMono (packedBetaDegree n k) := by
  intro i j hij
  change i.val<j.val at hij
  unfold packedBetaDegree
  split_ifs <;> omega

theorem packedBeta_staircase (n k:ℕ) (i:Fin (2*n+k)) :
    packedBetaDegree n k i-i.val = if i.val<2*n then 0 else i.val-2*n+1 := by
  unfold packedBetaDegree
  split_ifs <;> omega

theorem packedBeta_union (n k:ℕ) :
    Finset.univ.image (packedBetaDegree n k)=
    ((Finset.range n).image (fun j=>2*j)) ∪ ((Finset.range (n+k)).image (fun j=>2*j+1)) := by
  classical
  ext b
  simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    unfold packedBetaDegree
    split_ifs with hi
    · by_cases hp:i.val%2=0
      · exact Or.inl ⟨i.val/2,by omega,by omega⟩
      · exact Or.inr ⟨i.val/2,by omega,by omega⟩
    · exact Or.inr ⟨n+(i.val-2*n),by have:=i.isLt;omega,by omega⟩
  · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
    · let j : Fin (2*n+k):=⟨2*i,by omega⟩
      exact ⟨j,by simp [packedBetaDegree,j,show 2*i<2*n by omega]⟩
    · by_cases hh:i<n
      · let j:Fin (2*n+k):=⟨2*i+1,by omega⟩
        exact ⟨j,by simp [packedBetaDegree,j,show 2*i+1<2*n by omega]⟩
      · let j:Fin (2*n+k):=⟨2*n+(i-n),by omega⟩
        refine ⟨j,?_⟩
        simp [packedBetaDegree,j,show ¬2*n+(i-n)<2*n by omega]
        omega

def betaHermiteWronskian (M n k:ℕ) : ℂ[X] :=
    (wronskianMatrix fun i=>probabilistsHermite (rectBetaSequence M n k i)).det

theorem betaHermiteWronskian_eq_mixed (M n k:ℕ) :
    betaHermiteWronskian M n k=mixedHermiteWronskian M n k := by
  unfold betaHermiteWronskian mixedHermiteWronskian
  have he : (fun i=>probabilistsHermite (rectBetaSequence M n k i))=
      oddHermitePrefix (fun j:Fin n=>probabilistsHermite (2*(M+j.val))) (n+k) 0 := by
    funext i
    by_cases hi : i.val<n+k
    · rw [rectBetaSequence,if_pos hi,oddHermitePrefix_left _ i hi]
      simp
    · rw [rectBetaSequence,if_neg hi,oddHermitePrefix_right _ i (by omega)]
  rw [he]

/-- The first half of Corollary 1.4 in canonical abacus degree order.
M=m+1 is the width and n=ℓ is the height of the nonempty quotient. -/
theorem rectangular_one_sided_beta_Hermite (m n k:ℕ) (hn:0<n) :
    (betaHermiteWronskian (m+1) n k).rootMultiplicity 0=k*(k+1)/2 ∧
    (∀ z:ℂ,z≠0→(betaHermiteWronskian (m+1) n k).IsRoot z→
      (betaHermiteWronskian (m+1) n k).rootMultiplicity z=1) := by
  rw [betaHermiteWronskian_eq_mixed]
  exact rectangular_runner_zero_Hermite _ n k hn

/-- Sorting the beta degrees, or choosing any other column order, does
not alter the conclusion. -/
theorem rectangular_beta_any_order (m n k:ℕ) (hn:0<n)
    (e:Equiv.Perm (Fin (n+(n+k)))) :
    let P := (wronskianMatrix fun i=>probabilistsHermite (rectBetaSequence (m+1) n k (e i))).det
    P.rootMultiplicity 0=k*(k+1)/2 ∧
    (∀ z:ℂ,z≠0→P.IsRoot z→P.rootMultiplicity z=1) := by
  let P := (wronskianMatrix fun i=>probabilistsHermite (rectBetaSequence (m+1) n k (e i))).det
  let Q := betaHermiteWronskian (m+1) n k
  have hP : P=Polynomial.C ((Equiv.Perm.sign e:ℤ):ℂ)*Q := by
    let W:=wronskianMatrix fun i=>probabilistsHermite (rectBetaSequence (m+1) n k i)
    have hM : wronskianMatrix (fun i=>probabilistsHermite (rectBetaSequence (m+1) n k (e i))) =
        W.submatrix id e := by rfl
    unfold P Q betaHermiteWronskian
    rw [hM,Matrix.det_permute']
    simp [W]
  have hs : ((Equiv.Perm.sign e:ℤ):ℂ)≠0 := by exact_mod_cast (Units.ne_zero (Equiv.Perm.sign e))
  obtain ⟨c,hc,hc'⟩ := mixedHermite_identity (m+1) n k
  have hQ : Q=Polynomial.C c * X^(tri (k+1))*(laguerreLadder (m+1) n (-((n+k:ℕ):ℂ)-1/2)).comp halfSquare := by
    unfold Q
    rw [betaHermiteWronskian_eq_mixed,hc']
  have hall : P=Polynomial.C (((Equiv.Perm.sign e:ℤ):ℂ)*c)*X^(tri (k+1))*
      (laguerreLadder (m+1) n (-((n+k:ℕ):ℂ)-1/2)).comp halfSquare := by
    rw [hP,hQ,Polynomial.C_mul]
    ring
  have hp:=composed_ladder_simple _ _ (tri (k+1)) (mul_ne_zero hs hc)
    (laguerreLadder_origin_ne (m+1) n _ (negative_half_alpha (n+k)))
    (fun z hz hr=>laguerreLadder_nonzero_simple (m+1) n hn _ z (negative_half_alpha (n+k)) hz hr)
  have ht:tri (k+1)=k*(k+1)/2 := by unfold tri;rw [Nat.add_sub_cancel,mul_comm]
  change P.rootMultiplicity 0=_ ∧ (∀ z:ℂ,z≠0→P.IsRoot z→P.rootMultiplicity z=1)
  rw [hall]
  exact ⟨hp.1.trans ht,hp.2⟩

end
end LaguerreDiscriminant
