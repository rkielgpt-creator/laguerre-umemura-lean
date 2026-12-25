module
public import LaguerreMasudaParameter
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section

theorem simpleAt_mul_constant (f : ℂ[X]) (c z : ℂ) (hc : c≠0)
    (h : simpleAt f z) : simpleAt (Polynomial.C c*f) z := by
  unfold simpleAt at *
  rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.derivative_C_mul,
    Polynomial.eval_mul,Polynomial.eval_C]
  exact h.imp (mul_ne_zero hc) (mul_ne_zero hc)

theorem masudaTop_simple_of_adjacent {m : ℕ} {z : ℂ} (hz:z≠0)
    (hH : ∀ s:ℂ,simpleAt (Rm m 1 s) z)
    (hV : ∀ s:ℂ,simpleAt (Rm m 0 s) z) (r:ℂ) :
    simpleAt (Rm (m+1) 0 r) z := by
  by_contra h
  have hbad : ∀ j:ℕ, ¬ simpleAt (Rm (m+1) 0 (r+2*(j:ℂ))) z := by
    intro j
    induction j with
    | zero => simpa using h
    | succ j ih =>
      have hj := masudaBoundary_bad_shift hz ih hH hV
      rwa [show r+2*(j:ℂ)+2=r+2*((j+1:ℕ):ℂ) by push_cast;ring] at hj
  let f : ℕ→ℂ := fun j=>r+2*(j:ℂ)
  have hinj : Function.Injective f := by
    intro i j hij
    dsimp [f] at hij
    have hh : (i:ℂ)=(j:ℂ) := by linear_combination hij / 2
    exact_mod_cast hh
  have hroots : Set.range f ⊆ {s | (masudaParameterJet (m+1) 0 0 z).IsRoot s} := by
    rintro s ⟨j,rfl⟩
    have hj:=hbad j
    unfold simpleAt at hj
    push_neg at hj
    change (masudaParameterJet (m+1) 0 0 z).eval (f j)=0
    simpa [f,masudaParameterJet_eval] using hj.1
  exact masudaParameterTop_ne (m+1) z
    (Polynomial.eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective hinj).mono hroots))

/-- Unconditional all-index simplicity at every nonzero argument, using
interior mixed Toda and Hirota product identities and boundary parameter
shift propagation. -/
theorem masudaAll_simpleAt (m n : ℕ) (r z : ℂ) (hz:z≠0) :
    simpleAt (Rm m n r) z := by
  have h : ∀ k : ℕ, ∀ i j : ℕ, i+j=k → ∀ s : ℂ, simpleAt (Rm i j s) z := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k hk =>
      have hs : ∀ i j:ℕ,i+j<k → ∀ s:ℂ,simpleAt (Rm i j s) z :=
        fun i j hi s=>hk (i+j) hi i j rfl s
      have hinter : ∀ i j:ℕ, (i+1)+(j+1)=k → ∀ s:ℂ,simpleAt (Rm (i+1) (j+1) s) z := by
        intro i j hij s
        exact simpleAt_of_diagonal hz (hs i j (by omega) s)
          (hs (i+1) j (by omega) (s+1)) (hs i (j+1) (by omega) (s-1))
      have htop : ∀ i:ℕ,i=k → ∀ s:ℂ,simpleAt (Rm i 0 s) z := by
        intro i hi s
        cases i with
        | zero =>
          change simpleAt (masudaPolynomial 0 0 s) z
          rw [masudaPolynomial_00]
          exact Or.inl (by simp)
        | succ i =>
          cases i with
          | zero =>
            change simpleAt (masudaPolynomial 1 0 s) z
            rw [masudaPolynomial_10]
            exact Or.inr (by norm_num [Polynomial.derivative_mul])
          | succ i =>
            apply masudaTop_simple_of_adjacent hz _ _ s
            · intro t
              exact hinter i 0 (by omega) t
            · exact hs (i+1) 0 (by omega)
      intro i j hij s
      cases i with
      | zero =>
        have hT:=htop j (by omega) (-s)
        have hR:=masudaPolynomial_neg_param 0 j (-s)
        rw [neg_neg] at hR
        change simpleAt (masudaPolynomial 0 j s) z
        rw [hR]
        unfold masudaS
        exact simpleAt_mul_constant _ _ _ (pow_ne_zero _ (by norm_num)) hT
      | succ i =>
        cases j with
        | zero => exact htop (i+1) (by omega) s
        | succ j => exact hinter i j hij s
  exact h (m+n) m n rfl r

/-- Published Theorem 7.5: no nonzero root of any actual monic Umemura
polynomial is multiple, for every complex parameter. -/
theorem umemura_nonzero_roots_simple (m n : ℕ) (a z : ℂ) (hz:z≠0)
    (hroot : (umemura m n a).IsRoot z) :
    (umemura m n a).rootMultiplicity z=1 := by
  let f:=umemura m n a
  have h:=masudaAll_simpleAt m n (-a-((m+n:ℕ):ℂ)) z hz
  change simpleAt (masudaPolynomial m n (-a-((m+n:ℕ):ℂ))) z at h
  unfold masudaPolynomial at h
  rw [show -(-a-((m+n:ℕ):ℂ))-((m+n:ℕ):ℂ)=a by ring] at h
  have hf0 : f.eval z=0:=hroot
  have hf : simpleAt f z := by
    unfold simpleAt at h ⊢
    rw [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.derivative_C_mul,
      Polynomial.eval_mul,Polynomial.eval_C] at h
    exact h.imp (fun h hh=>h (by exact mul_eq_zero_of_right _ hh)) (fun h hh=>h (by exact mul_eq_zero_of_right _ hh))
  have hder : f.derivative.eval z≠0:=hf.resolve_left (by simp [hf0])
  have hn : f≠0 := (umemura_monic m n a).ne_zero
  have hpos := (Polynomial.rootMultiplicity_pos hn).2 hroot
  have hle : f.rootMultiplicity z≤1 := by
    by_contra! hbad
    have hbad' := (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative (n:=1) hn).1 hbad 1 le_rfl
    exact hder (by simpa using hbad')
  change f.rootMultiplicity z=1
  omega
end
end LaguerreDiscriminant
