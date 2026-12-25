module
public import LaguerreRootBranches
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Filter
open scoped Topology
noncomputable section

def edgeWidth (j n k : ℕ) : ℕ := j+n+1-2*k

theorem edgeWidth_int {j n k : ℕ} (hkj : k ≤ j) (hkn : k ≤ n) :
    (edgeWidth j n k:ℤ)=edgeWeight j n k := by
  unfold edgeWidth edgeWeight
  push_cast [Nat.cast_sub (by omega : 2*k ≤ j+n+1)]
  ring

theorem edgeWidth_pos {j n k : ℕ} (hkj : k ≤ j) (hkn : k ≤ n) :
    0<edgeWidth j n k := by
  unfold edgeWidth
  omega

theorem vertexExponent_diff {j n k : ℕ} (hk : 0<k) (hkj : k ≤ j) (hkn : k ≤ n) :
    vertexExponent j n (k-1)=vertexExponent j n k+edgeWidth j n k := by
  have hh : (vertexExponent j n (k-1):ℤ) =
      ((vertexExponent j n k:ℤ)+(edgeWidth j n k:ℤ)) := by
    rw [vertexExponent_int (by omega : k-1 ≤ j) (by omega : k-1 ≤ n),vertexExponent_int hkj hkn,
      edgeWidth_int hkj hkn,show ((k-1:ℕ):ℤ)=(k:ℤ)-1 by omega]
    unfold edgeWeight
    ring
  exact_mod_cast hh

/-- Exact local analytic rays from a complete supported Newton edge.  Every
nonzero root of the initial binomial lifts to a branch parametrized by
δ=t^h, whose normalized value tends to that binomial root. -/
theorem boundary_root_branch (P : BiPoly) {j n k : ℕ} (hk : 0<k)
    (hkj : k ≤ j) (hkn : k ≤ n)
    (hver : ∀ r, r ≤ j → r ≤ n → ((P.coeff (vertexExponent j n r)).coeff r)≠0)
    (hsupp : ∀ e r, ((P.coeff e).coeff r)≠0 →
      ((vertexExponent j n k:ℤ)+edgeWeight j n k*k  ≤  (e:ℤ)+edgeWeight j n k*r) ∧
      ((vertexExponent j n k:ℤ)+edgeWeight j n k*k = (e:ℤ)+edgeWeight j n k*r ↔
        (r=k ∨ r+1=k) ∧ e=vertexExponent j n r))
    (w : ℂ) (hw : w≠0)
    (hr : ((P.coeff (vertexExponent j n (k-1))).coeff (k-1))*w^(edgeWidth j n k) +
      ((P.coeff (vertexExponent j n k)).coeff k)=0) :
    ∃ u : ℂ→ℂ, u 0=w ∧ ContinuousAt u 0 ∧
      (∀ᶠ t in 𝓝 (0:ℂ), (P.map (Polynomial.evalRingHom (t^(edgeWidth j n k)))).eval (t*u t)=0) := by
  let h := edgeWidth j n k
  let e0 := vertexExponent j n (k-1)
  let e1 := vertexExponent j n k
  let L := e1+h*k
  have hdiff : e0=e1+h := vertexExponent_diff hk hkj hkn
  have hh : 0<h := edgeWidth_pos hkj hkn
  have hcast : (h:ℤ)=edgeWeight j n k := edgeWidth_int hkj hkn
  have he0 : e0+h*(k-1)=L := by
    rw [hdiff]
    calc
      _ = e1+h*((k-1)+1) := by ring
      _ = L := by rw [show k-1+1=k by omega]
  have he1 : e1+h*k=L := rfl
  have hc0 := hver (k-1) (by omega) (by omega)
  have hc1 := hver k hkj hkn
  have hb (e : ℕ) (he : e∈P.support) (r : ℕ) (hr : r∈(P.coeff e).support) : L ≤ e+h*r := by
    have hbound := (hsupp e r (Polynomial.mem_support_iff.mp hr)).1
    rw [←hcast] at hbound
    exact_mod_cast hbound
  have hs (e : ℕ) (he : e∈P.support) (r : ℕ) (hr : r∈(P.coeff e).support)
      (heq : e+h*r=L) : (e=e0 ∧ r=k-1) ∨ (e=e1 ∧ r=k) := by
    have hsupp' := (hsupp e r (Polynomial.mem_support_iff.mp hr)).2
    rw [←hcast] at hsupp'
    have hh' : (vertexExponent j n k:ℤ)+(h:ℤ)*k=(e:ℤ)+(h:ℤ)*r := by
      exact_mod_cast heq.symm
    obtain ⟨hrk,he⟩ := hsupp'.mp hh'
    rcases hrk with hrk|hrk
    · subst r
      exact Or.inr ⟨he,rfl⟩
    · have hrr : r=k-1 := by omega
      subst r
      exact Or.inl ⟨he,rfl⟩
  exact edge_root_branch P h L e0 e1 (k-1) k hb hh hdiff he0 he1 hc0 hc1 hs w hw hr

theorem firstRegime_root_branch {m n j k : ℕ} (hj : j ≤ m+1)
    (hk : 0<k) (hkj : k ≤ j) (hkn : k ≤ n) (w : ℂ) (hw : w≠0)
    (hr : (((deformedWronskian m n j).coeff (vertexExponent j n (k-1))).coeff (k-1))*w^(edgeWidth j n k)+
      (((deformedWronskian m n j).coeff (vertexExponent j n k)).coeff k)=0) :
    ∃ u : ℂ→ℂ, u 0=w ∧ ContinuousAt u 0 ∧
      (∀ᶠ t in 𝓝 (0:ℂ), (laguerreT m n (t^(edgeWidth j n k)-j-n)).eval (t*u t)=0) := by
  obtain ⟨u,hu,hcont,hevent⟩ := boundary_root_branch (deformedWronskian m n j) hk hkj hkn
    (fun r hrj hrn => deformedWronskian_vertex_nonzero hj hrn hrj)
    (fun e r hne => deformedWronskian_edge_support hj hk hkj hkn hne) w hw hr
  exact ⟨u,hu,hcont,by simpa only [deformedWronskian_specialize_T] using hevent⟩

theorem secondRegime_root_branch {m n j k : ℕ} (hn : 0<n)
    (hj1 : m+1<j) (hj2 : j ≤ m+n+1) (hk : 0<k)
    (hkj : k ≤ m+n+1-j) (hkn : k ≤ m+1) (w : ℂ) (hw : w≠0)
    (hr : (((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) (k-1))).coeff (k-1))*
      w^(edgeWidth (m+n+1-j) (m+1) k)+
      (((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) k)).coeff k)=0) :
    ∃ u : ℂ→ℂ, u 0=w ∧ ContinuousAt u 0 ∧
      (∀ᶠ t in 𝓝 (0:ℂ), (laguerreT m n (t^(edgeWidth (m+n+1-j) (m+1) k)-j-n)).eval (t*u t)=0) := by
  obtain ⟨u,hu,hcont,hevent⟩ := boundary_root_branch (deformedWronskian m n j) hk hkj hkn
    (fun r hrj hrn => secondRegime_vertex_nonzero hn hj1 hj2 hrn hrj)
    (fun e r hne => secondRegime_edge_support hn hj1 hj2 hk hkj hkn hne) w hw hr
  exact ⟨u,hu,hcont,by simpa only [deformedWronskian_specialize_T] using hevent⟩

end
end LaguerreDiscriminant
