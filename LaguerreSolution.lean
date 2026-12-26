module

public import LaguerreSpecification
public import LaguerreSpecialization
public import LaguerreDirectionalJoin
public import LaguerreNormalization
public import LaguerrePublishedFactors
public import LaguerreVertexNonzero
public import LaguerreNewtonEdges
public import LaguerreSecondRegime
public import LaguerreRealRays
public import LaguerreNonzeroBranches
public import LaguerreClusterComplete
public import LaguerreAllSimplicity
public import LaguerreHermiteCorollary
public import LaguerreBetaConjugacy
public import LaguerreUmemuraDegree
public import LaguerreUmemuraMonic
public import LaguerreUmemuraDetReflect
public import LaguerreMasudaMixedToda
public import LaguerreUmemuraSigma
public import LaguerreUmemuraRootSimple
public import PainleveResidue

@[expose] public section
namespace LaguerrePalomar
open LaguerrePaperSpec PainlevePaperSpec
open Polynomial Matrix Finset Filter Asymptotics
open scoped Topology
noncomputable section

theorem laguerreT_eq_rectangular (m n : ℕ) (μ : ℂ) :
    laguerreT m n μ=rectangularWronskian m n (μ+n) := by
  exact LaguerreDiscriminant.laguerreT_eq_rectangular m n μ

theorem laguerreT_degree (m n : ℕ) (μ : ℂ) :
    (laguerreT m n μ).natDegree=n*(m+1) := by
  exact LaguerreDiscriminant.laguerreT_degree m n μ

theorem laguerreT_leadingCoeff (m n : ℕ) (μ : ℂ) :
    (laguerreT m n μ).leadingCoeff=(-1:ℂ)^(n*(2*m+n+1)/2)*
      ∏ j : Fin n,(j.val.factorial:ℂ)/((m+j.val+1).factorial:ℂ) := by
  exact LaguerreDiscriminant.laguerreT_leadingCoeff m n μ

theorem laguerre_discriminant_formula_ge (m k:ℕ) (hk:0<k) (μ:ℂ) :
    (laguerreT m (m+k) μ).discr =
      (-1:ℂ)^((m+1)*((m+k)/2)) *
      (laguerreT m (m+k) μ).leadingCoeff^(2*((m+k)*(m+1)-1)) *
      ((((∏ i∈range m,radix i ^ ((i+1)^3)) *
       (∏ i∈range k,radix (m+i)^((m+i+1)*(m+1)^2)) *
       (∏ i∈range m,radix (m+k+i)^((m+k+i+1)*(m-i)^2))) /
      (∏ i∈range m,radix i ^ (2*(i+1)*(m-i)*(m+k-i-1)))):ℝ) *
      ((∏ i∈range m, (μ+(m+k:ℕ)+((i+1:ℕ):ℂ))^(publishedF (m+k-1:ℚ) (i+1:ℚ))) *
      (∏ i∈range k, (μ+(m+k:ℕ)+((m+i+1:ℕ):ℂ))^(publishedF (m+k-1-i:ℚ) (m+1:ℚ))) *
      (∏ i∈range m, (μ+(m+k:ℕ)+((m+k+i+1:ℕ):ℂ))^(publishedF m (m-i:ℕ)))) := by
  exact LaguerreDiscriminant.laguerre_discriminant_formula_ge m k hk μ

theorem laguerre_discriminant_formula_le (n k:ℕ) (hn:0<n) (μ:ℂ) :
    (laguerreT (n+k) n μ).discr =
      (-1:ℂ)^((n+k+1)*(n/2)) *
      (laguerreT (n+k) n μ).leadingCoeff^(2*(n*(n+k+1)-1)) *
      ((((∏ i∈range n,radix i ^ ((i+1)^3)) *
       (∏ i∈range k,radix (n+i)^((n+i+1)*n^2)) *
       (∏ i∈range n,radix (n+k+i)^((n+k+i+1)*(n-i)^2))) /
      (∏ i∈range n,radix i ^ (2*(i+1)*(n+k-i)*(n-i-1)))):ℝ) *
      ((∏ i∈range n, (μ+n+((i+1:ℕ):ℂ))^(publishedF (n-1:ℚ) (i+1:ℚ))) *
      (∏ i∈range k, (μ+n+((n+i+1:ℕ):ℂ))^(publishedF (n+i:ℚ) n)) *
      (∏ i∈range n, (μ+n+((n+k+i+1:ℕ):ℂ))^(publishedF (n+k:ℚ) (n-i:ℕ)))) := by
  exact LaguerreDiscriminant.laguerre_discriminant_formula_le n k hn μ

theorem deformedWronskian_vertex_nonzero {m n j r : ℕ} (hj : j≤m+1) (hrn : r≤n) (hrj : r≤j) :
    ((deformedWronskian m n j).coeff (vertexExponent j n r)).coeff r≠0 := by
  exact LaguerreDiscriminant.deformedWronskian_vertex_nonzero hj hrn hrj

theorem deformedWronskian_left_zero {m n j r e : ℕ} (hj : j≤m+1) (hrn : r≤n) (hrj : r≤j)
    (he : e<vertexExponent j n r) :
    ((deformedWronskian m n j).coeff e).coeff r=0 := by
  exact LaguerreDiscriminant.deformedWronskian_left_zero hj hrn hrj he

theorem deformedWronskian_edge_support {m n j k e r : ℕ} (hj : j≤m+1)
    (hk : 0<k) (hkj : k≤j) (hkn : k≤n)
    (hne : ((deformedWronskian m n j).coeff e).coeff r≠0) :
    ((vertexExponent j n k:ℤ)+edgeWeight j n k*k ≤ (e:ℤ)+edgeWeight j n k*r) ∧
    ((vertexExponent j n k:ℤ)+edgeWeight j n k*k = (e:ℤ)+edgeWeight j n k*r ↔
      (r=k ∨ r+1=k) ∧ e=vertexExponent j n r) := by
  exact LaguerreDiscriminant.deformedWronskian_edge_support hj hk hkj hkn hne

theorem secondRegime_vertex_nonzero {m n j r : ℕ} (hn : 0<n) (hj1 : m+1<j)
    (hj2 : j≤m+n+1) (hrn : r≤m+1) (hrj : r≤m+n+1-j) :
    ((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) r)).coeff r≠0 := by
  exact LaguerreDiscriminant.secondRegime_vertex_nonzero hn hj1 hj2 hrn hrj

theorem secondRegime_left_zero {m n j e r : ℕ} (hn : 0<n) (hj1 : m+1<j)
    (hj2 : j≤m+n+1) (hrn : r≤m+1) (hrj : r≤m+n+1-j)
    (he : e<vertexExponent (m+n+1-j) (m+1) r) :
    ((deformedWronskian m n j).coeff e).coeff r=0 := by
  exact LaguerreDiscriminant.secondRegime_left_zero hn hj1 hj2 hrn hrj he

theorem secondRegime_edge_support {m n j k e r : ℕ} (hn : 0<n)
    (hj1 : m+1<j) (hj2 : j≤m+n+1) (hk : 0<k)
    (hkj : k≤m+n+1-j) (hkn : k≤m+1)
    (hne : ((deformedWronskian m n j).coeff e).coeff r≠0) :
    ((vertexExponent (m+n+1-j) (m+1) k:ℤ)+edgeWeight (m+n+1-j) (m+1) k*k ≤
      (e:ℤ)+edgeWeight (m+n+1-j) (m+1) k*r) ∧
    ((vertexExponent (m+n+1-j) (m+1) k:ℤ)+edgeWeight (m+n+1-j) (m+1) k*k =
      (e:ℤ)+edgeWeight (m+n+1-j) (m+1) k*r ↔
      (r=k ∨ r+1=k) ∧ e=vertexExponent (m+n+1-j) (m+1) r) := by
  exact LaguerreDiscriminant.secondRegime_edge_support hn hj1 hj2 hk hkj hkn hne

theorem laguerreT_origin_multiplicity_all {m n j : ℕ} (hn : 0<n) (hj : j≤m+n+1) :
    (laguerreT m n (-(j:ℂ)-n)).rootMultiplicity 0 =
      min (j*n) ((m+1)*(m+n+1-j)) := by
  exact LaguerreDiscriminant.laguerreT_origin_multiplicity_all hn hj

theorem firstRegime_real_ray_error {m n j r:ℕ} (hj:j≤m+1) (hr:0<r) (hrn:r≤n) (hrj:r≤j) :
    ∃ ρ:ℝ, 0<ρ ∧ ∀ σ w:ℂ, σ≠0→w^(edgeWidth j n r)=σ*(-1:ℂ)^(n+r) →
      ∃ z:ℝ→ℂ,
        (∀ᶠ (ε:ℝ) in 𝓝[>] (0:ℝ),(laguerreT m n (σ*(ε:ℂ)-j-n)).eval (z ε)=0) ∧
        (fun ε:ℝ=>z ε-(ρ:ℂ)*((ε^(1/(edgeWidth j n r:ℝ)):ℝ):ℂ)*w)=O[𝓝[>] (0:ℝ)]
          (fun ε:ℝ=>((ε^(2/(edgeWidth j n r:ℝ)):ℝ):ℂ)) := by
  exact LaguerreDiscriminant.firstRegime_real_ray_error hj hr hrn hrj

theorem secondRegime_real_ray_error {m n j r:ℕ} (hn:0<n) (hj1:m+1<j) (hj2:j≤m+n+1)
    (hr:0<r) (hrn:r≤m+1) (hrj:r≤m+n+1-j) :
    ∃ ρ:ℝ, 0<ρ ∧ ∀ σ w:ℂ, σ≠0→w^(edgeWidth (m+n+1-j) (m+1) r)=σ*(-1:ℂ)^(n+(j-m+r-1)) →
      ∃ z:ℝ→ℂ,
        (∀ᶠ (ε:ℝ) in 𝓝[>] (0:ℝ),(laguerreT m n (σ*(ε:ℂ)-j-n)).eval (z ε)=0) ∧
        (fun ε:ℝ=>z ε-(ρ:ℂ)*((ε^(1/(edgeWidth (m+n+1-j) (m+1) r:ℝ)):ℝ):ℂ)*w)=O[𝓝[>] (0:ℝ)]
          (fun ε:ℝ=>((ε^(2/(edgeWidth (m+n+1-j) (m+1) r:ℝ)):ℝ):ℂ)) := by
  exact LaguerreDiscriminant.secondRegime_real_ray_error hn hj1 hj2 hr hrn hrj

theorem firstRegime_all_branches {m n j:ℕ} (hn:0<n) (hj:j≤m+1) : actualAllBranches m n j j n := by
  exact LaguerreDiscriminant.firstRegime_all_branches hn hj

theorem secondRegime_all_branches {m n j:ℕ} (hn:0<n) (hj1:m+1<j) (hj2:j≤m+n+1) : actualAllBranches m n j (m+n+1-j) (m+1) := by
  exact LaguerreDiscriminant.secondRegime_all_branches hn hj1 hj2

theorem firstRegime_complete_groups {m n j:ℕ} (hn:0<n) (hj:j≤m+1) :
    completeOriginGroups m n j j n := by
  exact LaguerreDiscriminant.firstRegime_complete_groups hn hj

theorem secondRegime_complete_groups {m n j:ℕ} (hn:0<n) (hj1:m+1<j) (hj2:j≤m+n+1) :
    completeOriginGroups m n j (m+n+1-j) (m+1) := by
  exact LaguerreDiscriminant.secondRegime_complete_groups hn hj1 hj2

theorem laguerre_nonzero_roots_simple (m n:ℕ) (hn:0<n) (μ z:ℂ)
    (hz:z≠0) (hr:(laguerreT m n μ).IsRoot z) :
    (laguerreT m n μ).rootMultiplicity z=1 := by
  exact LaguerreDiscriminant.laguerre_nonzero_roots_simple m n hn μ z hz hr

private theorem hermite_spec_eq : ∀ n, LaguerrePaperSpec.probabilistsHermite n =
    LaguerreDiscriminant.probabilistsHermite n
  | 0 => rfl
  | 1 => rfl
  | n+2 => by
    rw [LaguerrePaperSpec.probabilistsHermite, LaguerreDiscriminant.probabilistsHermite,
      hermite_spec_eq (n+1), hermite_spec_eq n]

private theorem hermite_wronskian_spec_eq {n:ℕ} (d:Fin n→ℕ) :
    LaguerrePaperSpec.hermiteDegreeWronskian d =
    LaguerreDiscriminant.hermiteDegreeWronskian d := by
  unfold LaguerrePaperSpec.hermiteDegreeWronskian LaguerreDiscriminant.hermiteDegreeWronskian
  simp only [hermite_spec_eq]
  rfl

theorem same_parity_Hermite_ladder (N r:ℕ) (hr:0<r) :
    let P := (wronskianMatrix fun j:Fin r=>probabilistsHermite (N+2*j.val)).det
    P.rootMultiplicity 0=(if N%2=0 then r*(r-1)/2 else r*(r+1)/2) ∧
    (∀ z:ℂ,z≠0→P.IsRoot z→P.rootMultiplicity z=1) := by
  simp only [hermite_spec_eq]
  exact LaguerreDiscriminant.same_parity_Hermite_ladder N r hr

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
  simp only [hermite_wronskian_spec_eq]
  exact LaguerreDiscriminant.rectangular_one_sided_Hermite_and_conjugate_sorted m n q hn

theorem umemura_degree (m n : ℕ) (κ : ℂ) :
    (umemura m n κ).natDegree = (m*(m+1)+n*(n+1))/2 := by
  exact LaguerreDiscriminant.umemura_degree m n κ

theorem umemura_monic (m n : ℕ) (κ : ℂ) : (umemura m n κ).Monic := by
  exact LaguerreDiscriminant.umemura_monic m n κ

theorem umemura_reflect (m n : ℕ) (a : ℂ) :
    umemura m n a=umemura n m (-a-2*(m+n:ℕ)) := by
  exact LaguerreDiscriminant.umemura_reflect m n a

theorem umemuraMixedToda_diagonal (m n : ℕ) (a : ℂ) :
    let f := umemura (m+1) (n+1) a
    let g := umemura m n (a+2)
    todaBilinear Polynomial.X (Polynomial.C ((m:ℂ)+(n:ℂ)+2))
      f f.derivative f.derivative.derivative g g.derivative g.derivative.derivative=0 := by
  exact LaguerreDiscriminant.umemuraMixedToda_diagonal m n a

theorem umemuraMixedToda_anti (m n : ℕ) (a : ℂ) :
    let f := umemura (m+1) n a
    let g := umemura m (n+1) a
    todaBilinear Polynomial.X (Polynomial.C ((m:ℂ)-(n:ℂ)))
      f f.derivative f.derivative.derivative g g.derivative g.derivative.derivative=0 := by
  exact LaguerreDiscriminant.umemuraMixedToda_anti m n a

theorem umemura_sigma_diagonal (m n : ℕ) (κ : ℂ) :
    rfSigmaEq (sigmaLog (umemura (m+1) (n+1) (2*κ))
      ((n:ℂ)+1+κ) (κ-1/2) (-(m:ℂ)-3/2))
      ((n:ℂ)+1+κ) (κ-1/2) (-(m:ℂ)-3/2) := by
  exact LaguerreDiscriminant.umemura_sigma_diagonal m n κ

theorem umemura_sigma_anti (m n : ℕ) (κ : ℂ) :
    rfSigmaEq (sigmaLog (umemura (m+1) n (2*κ))
      (κ-1/2) (κ+(n:ℂ)) (-(m:ℂ)-3/2))
      (κ-1/2) (κ+(n:ℂ)) (-(m:ℂ)-3/2) := by
  exact LaguerreDiscriminant.umemura_sigma_anti m n κ

theorem umemura_nonzero_roots_simple (m n : ℕ) (a z : ℂ) (hz:z≠0)
    (hroot : (umemura m n a).IsRoot z) :
    (umemura m n a).rootMultiplicity z=1 := by
  exact LaguerreDiscriminant.umemura_nonzero_roots_simple m n a z hz hroot

theorem residue_rigidity {f : LS} {z0 ν1 ν2 ν3 c : ℂ} {r : ℤ}
    (hz : z0≠0) (hc : c≠0) (hr : r<0) (hl : Lead f r c)
    (heq : SigmaEq f z0 ν1 ν2 ν3) : r = -1 ∧ c=z0 := by
  exact PainleveV.residue_rigidity hz hc hr hl heq

/-- The bivariate polynomial whose coefficients occur in equation (1.8)
specializes to the original Hankel determinant at the stated parameter. -/
theorem deformedWronskian_specializes_to_T (m n j : ℕ) (δ : ℂ) :
    (deformedWronskian m n j).map (Polynomial.evalRingHom δ) =
      laguerreT m n (δ-j-n) := by
  exact LaguerreDiscriminant.deformedWronskian_specialize_T m n j δ

/-- The exact amplitude in published equation (1.9), together with the actual ray error. -/
theorem firstRegime_exact_amplitude_real_ray {m n j r:ℕ} (hj:j≤m+1) (hr:0<r) (hrn:r≤n) (hrj:r≤j) :
    ∃ ρ:ℝ, 0<ρ ∧
      -((((deformedWronskian m n j).coeff (vertexExponent j n r)).coeff r) /
      (((deformedWronskian m n j).coeff (vertexExponent j n (r-1))).coeff (r-1))) = (-1:ℂ)^(n+r)*(ρ:ℂ)^(edgeWidth j n r) ∧
      ρ=‖(((deformedWronskian m n j).coeff (vertexExponent j n r)).coeff r) /
      (((deformedWronskian m n j).coeff (vertexExponent j n (r-1))).coeff (r-1))‖^(1/(edgeWidth j n r:ℝ)) ∧
      ∀ σ w:ℂ, σ≠0→w^(edgeWidth j n r)=σ*(-1:ℂ)^(n+r) →
      ∃ z:ℝ→ℂ,
        (∀ᶠ (ε:ℝ) in 𝓝[>] (0:ℝ),(laguerreT m n (σ*(ε:ℂ)-j-n)).eval (z ε)=0) ∧
        (fun ε:ℝ=>z ε-(ρ:ℂ)*((ε^(1/(edgeWidth j n r:ℝ))):ℝ)*w)=O[𝓝[>] (0:ℝ)]
          (fun ε:ℝ=>((ε^(2/(edgeWidth j n r:ℝ)):ℝ):ℂ)) := by
  obtain ⟨ρ,hρ,heq,hbranch⟩ :=
    LaguerreDiscriminant.firstRegime_normalized_rays_differentiable hj hr hrn hrj
  have hh : 0<edgeWidth j n r := LaguerreDiscriminant.edgeWidth_pos hrj hrn
  have heq' : -((((deformedWronskian m n j).coeff (vertexExponent j n r)).coeff r) /
      (((deformedWronskian m n j).coeff (vertexExponent j n (r-1))).coeff (r-1))) = (-1:ℂ)^(n+r)*(ρ:ℂ)^(edgeWidth j n r) := by
    rw [← neg_div]
    exact heq
  have hnorm : ‖(((deformedWronskian m n j).coeff (vertexExponent j n r)).coeff r) /
      (((deformedWronskian m n j).coeff (vertexExponent j n (r-1))).coeff (r-1))‖=ρ^(edgeWidth j n r) := by
    have hh' := congrArg norm heq'
    simpa [norm_neg,norm_mul,norm_pow,Complex.norm_of_nonneg hρ.le, abs_of_pos hρ] using hh'
  have hρexact : ρ=‖(((deformedWronskian m n j).coeff (vertexExponent j n r)).coeff r) /
      (((deformedWronskian m n j).coeff (vertexExponent j n (r-1))).coeff (r-1))‖^(1/(edgeWidth j n r:ℝ)) := by
    rw [hnorm,one_div,Real.pow_rpow_inv_natCast hρ.le hh.ne']
  refine ⟨ρ,hρ,heq',hρexact,?_⟩
  intro σ w hσ hw
  obtain ⟨v,hv,hd,he⟩ := hbranch σ w hσ hw
  exact LaguerreDiscriminant.ray_error_to_real hh ρ σ w v he
    (LaguerreDiscriminant.differentiable_ray_error v w ρ hv hd)

/-- The same exact amplitude and one uniform error bound for every finite ray-label family. -/
theorem firstRegime_exact_amplitude_uniform {ι:Type*} [Fintype ι] {m n j r:ℕ} (hj:j≤m+1) (hr:0<r) (hrn:r≤n) (hrj:r≤j)
    (σ:ℂ) (hσ:σ≠0) (w:ι→ℂ) (hw:∀ i,w i^(edgeWidth j n r)=σ*(-1:ℂ)^(n+r)) :
    ∃ ρ C:ℝ, 0<ρ ∧ 0<C ∧
      ρ=‖(((deformedWronskian m n j).coeff (vertexExponent j n r)).coeff r) /
      (((deformedWronskian m n j).coeff (vertexExponent j n (r-1))).coeff (r-1))‖^(1/(edgeWidth j n r:ℝ)) ∧
      ∃ z:ι→ℝ→ℂ, ∀ᶠ (ε:ℝ) in 𝓝[>] (0:ℝ), ∀ i,
        (laguerreT m n (σ*(ε:ℂ)-j-n)).eval (z i ε)=0 ∧
        ‖z i ε-(ρ:ℂ)*((ε^(1/(edgeWidth j n r:ℝ))):ℝ)*w i‖
          ≤ C*ε^(2/(edgeWidth j n r:ℝ)) := by
  obtain ⟨ρ,hρ,_,hρexact,hbranch⟩ := firstRegime_exact_amplitude_real_ray hj hr hrn hrj
  choose z hz herr using fun i=>hbranch σ (w i) hσ (hw i)
  obtain ⟨C,hC,huniform⟩ := LaguerreDiscriminant.finite_real_ray_uniform
    (fun _ : ι=>edgeWidth j n r)
    (fun i ε=>z i ε-(ρ:ℂ)*((ε^(1/(edgeWidth j n r:ℝ))):ℝ)*w i) herr
  refine ⟨ρ,C,hρ,hC,hρexact,z,?_⟩
  filter_upwards [Filter.eventually_all.mpr hz,huniform] with ε h1 h2
  exact fun i=>⟨h1 i,h2 i⟩

/-- The exact amplitude in published equation (1.9), together with the actual ray error. -/
theorem secondRegime_exact_amplitude_real_ray {m n j r:ℕ} (hn:0<n) (hj1:m+1<j) (hj2:j≤m+n+1)
    (hr:0<r) (hrn:r≤m+1) (hrj:r≤m+n+1-j) :
    ∃ ρ:ℝ, 0<ρ ∧
      -((((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) r)).coeff r) /
      (((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) (r-1))).coeff (r-1))) = (-1:ℂ)^(n+(j-m+r-1))*(ρ:ℂ)^(edgeWidth (m+n+1-j) (m+1) r) ∧
      ρ=‖(((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) r)).coeff r) /
      (((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) (r-1))).coeff (r-1))‖^(1/(edgeWidth (m+n+1-j) (m+1) r:ℝ)) ∧
      ∀ σ w:ℂ, σ≠0→w^(edgeWidth (m+n+1-j) (m+1) r)=σ*(-1:ℂ)^(n+(j-m+r-1)) →
      ∃ z:ℝ→ℂ,
        (∀ᶠ (ε:ℝ) in 𝓝[>] (0:ℝ),(laguerreT m n (σ*(ε:ℂ)-j-n)).eval (z ε)=0) ∧
        (fun ε:ℝ=>z ε-(ρ:ℂ)*((ε^(1/(edgeWidth (m+n+1-j) (m+1) r:ℝ))):ℝ)*w)=O[𝓝[>] (0:ℝ)]
          (fun ε:ℝ=>((ε^(2/(edgeWidth (m+n+1-j) (m+1) r:ℝ)):ℝ):ℂ)) := by
  obtain ⟨ρ,hρ,heq,hbranch⟩ :=
    LaguerreDiscriminant.secondRegime_normalized_rays_differentiable hn hj1 hj2 hr hrn hrj
  have hh : 0<edgeWidth (m+n+1-j) (m+1) r := LaguerreDiscriminant.edgeWidth_pos hrj hrn
  have heq' : -((((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) r)).coeff r) /
      (((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) (r-1))).coeff (r-1))) = (-1:ℂ)^(n+(j-m+r-1))*(ρ:ℂ)^(edgeWidth (m+n+1-j) (m+1) r) := by
    rw [← neg_div]
    exact heq
  have hnorm : ‖(((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) r)).coeff r) /
      (((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) (r-1))).coeff (r-1))‖=ρ^(edgeWidth (m+n+1-j) (m+1) r) := by
    have hh' := congrArg norm heq'
    simpa [norm_neg,norm_mul,norm_pow,Complex.norm_of_nonneg hρ.le, abs_of_pos hρ] using hh'
  have hρexact : ρ=‖(((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) r)).coeff r) /
      (((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) (r-1))).coeff (r-1))‖^(1/(edgeWidth (m+n+1-j) (m+1) r:ℝ)) := by
    rw [hnorm,one_div,Real.pow_rpow_inv_natCast hρ.le hh.ne']
  refine ⟨ρ,hρ,heq',hρexact,?_⟩
  intro σ w hσ hw
  obtain ⟨v,hv,hd,he⟩ := hbranch σ w hσ hw
  exact LaguerreDiscriminant.ray_error_to_real hh ρ σ w v he
    (LaguerreDiscriminant.differentiable_ray_error v w ρ hv hd)

/-- The same exact amplitude and one uniform error bound for every finite ray-label family. -/
theorem secondRegime_exact_amplitude_uniform {ι:Type*} [Fintype ι] {m n j r:ℕ} (hn:0<n) (hj1:m+1<j) (hj2:j≤m+n+1)
    (hr:0<r) (hrn:r≤m+1) (hrj:r≤m+n+1-j)
    (σ:ℂ) (hσ:σ≠0) (w:ι→ℂ) (hw:∀ i,w i^(edgeWidth (m+n+1-j) (m+1) r)=σ*(-1:ℂ)^(n+(j-m+r-1))) :
    ∃ ρ C:ℝ, 0<ρ ∧ 0<C ∧
      ρ=‖(((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) r)).coeff r) /
      (((deformedWronskian m n j).coeff (vertexExponent (m+n+1-j) (m+1) (r-1))).coeff (r-1))‖^(1/(edgeWidth (m+n+1-j) (m+1) r:ℝ)) ∧
      ∃ z:ι→ℝ→ℂ, ∀ᶠ (ε:ℝ) in 𝓝[>] (0:ℝ), ∀ i,
        (laguerreT m n (σ*(ε:ℂ)-j-n)).eval (z i ε)=0 ∧
        ‖z i ε-(ρ:ℂ)*((ε^(1/(edgeWidth (m+n+1-j) (m+1) r:ℝ))):ℝ)*w i‖
          ≤ C*ε^(2/(edgeWidth (m+n+1-j) (m+1) r:ℝ)) := by
  obtain ⟨ρ,hρ,_,hρexact,hbranch⟩ := secondRegime_exact_amplitude_real_ray hn hj1 hj2 hr hrn hrj
  choose z hz herr using fun i=>hbranch σ (w i) hσ (hw i)
  obtain ⟨C,hC,huniform⟩ := LaguerreDiscriminant.finite_real_ray_uniform
    (fun _ : ι=>edgeWidth (m+n+1-j) (m+1) r)
    (fun i ε=>z i ε-(ρ:ℂ)*((ε^(1/(edgeWidth (m+n+1-j) (m+1) r:ℝ))):ℝ)*w i) herr
  refine ⟨ρ,C,hρ,hC,hρexact,z,?_⟩
  filter_upwards [Filter.eventually_all.mpr hz,huniform] with ε h1 h2
  exact fun i=>⟨h1 i,h2 i⟩




theorem firstRegime_joint_directional_root_rays {m n j:ℕ}
    (hn:0<n)(hj:j≤m+1)(σ:ℂ)(hσ:σ≠0):
    actualDirectionalJoin m n j j n (fun k=>n+k.val+1) σ:=by
  exact LaguerreDiscriminant.firstRegime_joint_directional_root_rays hn hj σ hσ

theorem secondRegime_joint_directional_root_rays {m n j:ℕ}
    (hn:0<n)(hj1:m+1<j)(hj2:j≤m+n+1)(σ:ℂ)(hσ:σ≠0):
    actualDirectionalJoin m n j (m+n+1-j) (m+1)
      (fun k=>n+(j-m+(k.val+1)-1)) σ:=by
  exact LaguerreDiscriminant.secondRegime_joint_directional_root_rays hn hj1 hj2 σ hσ


end
end LaguerrePalomar
