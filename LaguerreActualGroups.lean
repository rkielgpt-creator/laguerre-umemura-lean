module
public import LaguerreAllRootGroups
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Filter Finset
open scoped Topology
noncomputable section

def edgePrevCoeff (m n j J N : ℕ) (k : Fin (min J N)) : ℂ :=
  ((deformedWronskian m n j).coeff (vertexExponent J N k.val)).coeff k.val

def edgeNextCoeff (m n j J N : ℕ) (k : Fin (min J N)) : ℂ :=
  ((deformedWronskian m n j).coeff (vertexExponent J N (k.val+1))).coeff (k.val+1)

/-- Complete simultaneous origin-cluster family for the actual published
Hankel determinant, with exact common ramification and all edge cardinalities.
No sign claim for the binomial coefficient ratio is made in this interface. -/
def actualOriginGroups (m n j J N : ℕ) : Prop :=
    ∃ (S : Fin (min J N)→Finset ℂ) (L : ℕ) (v : (Σ k, (S k : Type))→ℂ→ℂ),
      0<L ∧ (∀ k, (S k).card=edgeWidth J N (k.val+1)) ∧
      (∀ k : Fin (min J N), edgeWidth J N (k.val+1)∣L) ∧
      Fintype.card (Σ k, (S k : Type))=J*N ∧
      (∀ i : (Σ k, (S k : Type)), v i 0=i.2 ∧ ContinuousAt (v i) 0 ∧
        (i.2:ℂ)≠0 ∧ edgePrevCoeff m n j J N i.1*(i.2:ℂ)^(edgeWidth J N (i.1.val+1))+
          edgeNextCoeff m n j J N i.1=0) ∧
      (∀ᶠ t in 𝓝[≠] (0:ℂ),
        (∀ i : (Σ k, (S k : Type)),
          (laguerreT m n (t^L-j-n)).eval
            (t^(L/edgeWidth J N (i.1.val+1))*v i t)=0) ∧
        Function.Injective (fun i : (Σ k, (S k : Type)) => t^(L/edgeWidth J N (i.1.val+1))*v i t))

theorem actual_firstRegime_groups {m n j : ℕ} (hj : j ≤ m+1) :
    actualOriginGroups m n j j n := by
  unfold actualOriginGroups
  have ha (k : Fin (min j n)) : edgePrevCoeff m n j j n k≠0 := by
    exact deformedWronskian_vertex_nonzero hj (by have := k.isLt;omega) (by have := k.isLt;omega)
  have hb (k : Fin (min j n)) : edgeNextCoeff m n j j n k≠0 := by
    exact deformedWronskian_vertex_nonzero hj (by have := k.isLt;omega) (by have := k.isLt;omega)
  have hh := all_origin_branches (deformedWronskian m n j) j n _ _ ha hb
    (fun k w hw hr => boundary_root_branch (deformedWronskian m n j) (k:=k.val+1) (by omega)
      (by have := k.isLt;omega) (by have := k.isLt;omega)
      (fun r hrj hrn => deformedWronskian_vertex_nonzero hj hrn hrj)
      (fun e r hne => deformedWronskian_edge_support hj (by omega) (by have := k.isLt;omega)
        (by have := k.isLt;omega) hne) w hw (by simpa [edgePrevCoeff,edgeNextCoeff] using hr))
  simpa only [deformedWronskian_specialize_T] using hh

theorem actual_secondRegime_groups {m n j : ℕ} (hn : 0<n) (hj1 : m+1<j) (hj2 : j ≤ m+n+1) :
    actualOriginGroups m n j (m+n+1-j) (m+1) := by
  unfold actualOriginGroups
  let J := m+n+1-j
  let N := m+1
  have ha (k : Fin (min J N)) : edgePrevCoeff m n j J N k≠0 := by
    exact secondRegime_vertex_nonzero hn hj1 hj2 (by have := k.isLt;omega) (by have := k.isLt;omega)
  have hb (k : Fin (min J N)) : edgeNextCoeff m n j J N k≠0 := by
    exact secondRegime_vertex_nonzero hn hj1 hj2 (by have := k.isLt;omega) (by have := k.isLt;omega)
  have hh := all_origin_branches (deformedWronskian m n j) J N _ _ ha hb
    (fun k w hw hr => boundary_root_branch (deformedWronskian m n j) (k:=k.val+1) (by omega)
      (by have := k.isLt;omega) (by have := k.isLt;omega)
      (fun r hrj hrn => secondRegime_vertex_nonzero hn hj1 hj2 hrn hrj)
      (fun e r hne => secondRegime_edge_support hn hj1 hj2 (by omega)
        (by have := k.isLt;omega) (by have := k.isLt;omega) hne) w hw (by simpa [edgePrevCoeff,edgeNextCoeff] using hr))
  simpa only [deformedWronskian_specialize_T,J,N] using hh

end
end LaguerreDiscriminant
