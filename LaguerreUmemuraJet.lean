module
public import LaguerreMasudaMixedToda
public import Mathlib.Algebra.Polynomial.FieldDivision
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section

/-- No multiple root at the specified point, including the case in which
the polynomial does not vanish there. -/
def simpleAt (f : ℂ[X]) (z : ℂ) : Prop := f.eval z ≠ 0 ∨ f.derivative.eval z ≠ 0

def jet3Zero (f : ℂ[X]) (z : ℂ) : Prop :=
  f.eval z=0 ∧ f.derivative.eval z=0 ∧ f.derivative.derivative.eval z=0

theorem jet3_product_impossible {a b : ℂ[X]} {z : ℂ}
    (ha : simpleAt a z) (hb : simpleAt b z) (h : jet3Zero (a*b) z) : False := by
  rcases h with ⟨h0,h1,h2⟩
  simp only [Polynomial.eval_mul,Polynomial.derivative_mul,Polynomial.derivative_add,
    Polynomial.eval_add] at h0 h1 h2
  rcases mul_eq_zero.mp h0 with hz|hz
  · have ha' := ha.resolve_left (by simp [hz])
    rw [hz,zero_mul,add_zero] at h1
    have hb0 := (mul_eq_zero.mp h1).resolve_left ha'
    have hb' := hb.resolve_left (by simpa [hb0])
    rw [hz,hb0] at h2
    simp only [mul_zero,zero_mul,zero_add,add_zero] at h2
    exact (mul_ne_zero (by norm_num : (2:ℂ)≠0) (mul_ne_zero ha' hb'))
      (by linear_combination h2)
  · have hb' := hb.resolve_left (by simpa [hz])
    rw [hz,mul_zero,zero_add] at h1
    have ha0 := (mul_eq_zero.mp h1).resolve_right hb'
    have ha' := ha.resolve_left (by simpa [ha0])
    rw [ha0,hz] at h2
    simp only [mul_zero,zero_mul,zero_add,add_zero] at h2
    exact (mul_ne_zero (by norm_num : (2:ℂ)≠0) (mul_ne_zero ha' hb'))
      (by linear_combination h2)

/-- The actual mixed Toda relation and the two exact Hirota product
identities imply vanishing of three jets of each crossed product
whenever the first polynomial has a multiple root and the second is simple. -/
theorem mixedToda_jet3 {f g P Q : ℂ[X]} {d z : ℂ}
    (hz : z≠0)
    (hB : todaBilinear Polynomial.X (Polynomial.C d)
       f f.derivative f.derivative.derivative g g.derivative g.derivative.derivative=0)
    (hW : 4*masudaW f g=P-Q) (hG : 2*f*g=P+Q)
    (hf : f.eval z=0) (hf1 : f.derivative.eval z=0)
    (hg : simpleAt g z) : jet3Zero P z ∧ jet3Zero Q z := by
  have hB0:=congrArg (fun p : ℂ[X]=>p.eval z) hB
  have hB1:=congrArg (fun p : ℂ[X]=>p.derivative.eval z) hB
  simp only [todaBilinear,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_sub,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_ofNat,Polynomial.eval_zero,hf,hf1,
    zero_mul,mul_zero,zero_add,add_zero,sub_zero,zero_sub] at hB0
  simp only [todaBilinear,Polynomial.derivative_mul,Polynomial.derivative_add,
    Polynomial.derivative_sub,Polynomial.derivative_C,Polynomial.derivative_X,
    Polynomial.derivative_ofNat,Polynomial.derivative_zero,Polynomial.eval_mul,
    Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_C,Polynomial.eval_X,
    Polynomial.eval_ofNat,Polynomial.eval_zero,Polynomial.eval_one,hf,hf1,zero_mul,
    mul_zero,zero_add,add_zero,sub_zero,zero_sub,one_mul,mul_one] at hB1
  have hF2 : f.derivative.derivative.eval z=0 := by
    rcases hg with hg|hg
    · exact (mul_eq_zero.mp ((mul_eq_zero.mp hB0).resolve_left hz)).resolve_right hg
    · by_cases hG0 : g.eval z=0
      · rw [hG0] at hB1
        have hh : z*f.derivative.derivative.eval z*g.derivative.eval z=0 := by
          linear_combination -hB1
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hg)).resolve_left hz
      · exact (mul_eq_zero.mp ((mul_eq_zero.mp hB0).resolve_left hz)).resolve_right hG0
  have hF3G : f.derivative.derivative.derivative.eval z*g.eval z=0 := by
    rw [hF2] at hB1
    have hh : z*(f.derivative.derivative.derivative.eval z*g.eval z)=0 := by
      linear_combination hB1
    exact (mul_eq_zero.mp hh).resolve_left hz
  have hpg : P=f*g+2*masudaW f g := by
    apply mul_left_cancel₀ (show (2:ℂ[X])≠0 by norm_num)
    linear_combination -hG-hW
  have hqg : Q=f*g-2*masudaW f g := by
    apply mul_left_cancel₀ (show (2:ℂ[X])≠0 by norm_num)
    linear_combination -hG+hW
  rw [hpg,hqg]
  unfold jet3Zero
  constructor <;> constructor
  · simp [masudaW,hf,hf1]
  · constructor
    · simp [masudaW,Polynomial.derivative_mul,hf,hf1,hF2]
    · simp [masudaW,Polynomial.derivative_mul,hf,hf1,hF2,hF3G]
  · simp [masudaW,hf,hf1]
  · constructor
    · simp [masudaW,Polynomial.derivative_mul,hf,hf1,hF2]
    · simp [masudaW,Polynomial.derivative_mul,hf,hf1,hF2,hF3G]
theorem masudaDiagonal_jet3 {m n : ℕ} {r z : ℂ} (hz : z≠0)
    (hF0 : (Rm (m+1) (n+1) r).eval z=0)
    (hF1 : (Rm (m+1) (n+1) r).derivative.eval z=0)
    (hH : simpleAt (Rm m n r) z) :
    jet3Zero (Rm (m+1) n (r+1)*Rm m (n+1) (r-1)) z ∧
    jet3Zero (Rm (m+1) n (r-1)*Rm m (n+1) (r+1)) z := by
  apply mixedToda_jet3 hz (masudaMixedToda_diagonal m n r)
    (masudaPolynomial_hirota_9b m n r) _ hF0 hF1 hH
  have h:=masudaPolynomial_product_10b m n r
  linear_combination h

theorem masudaAnti_jet3 {m n : ℕ} {r z : ℂ} (hz : z≠0)
    (hF0 : (Rm (m+1) n r).eval z=0)
    (hF1 : (Rm (m+1) n r).derivative.eval z=0)
    (hH : simpleAt (Rm m (n+1) r) z) :
    jet3Zero (Rm (m+1) (n+1) (r+1)*Rm m n (r-1)) z ∧
    jet3Zero (Rm (m+1) (n+1) (r-1)*Rm m n (r+1)) z := by
  apply mixedToda_jet3 hz (masudaMixedToda_anti m n r)
    (masudaPolynomial_hirota_9a m n r) _ hF0 hF1 hH
  have h:=masudaPolynomial_product_10a m n r
  linear_combination h

theorem simpleAt_of_diagonal {m n : ℕ} {r z : ℂ} (hz:z≠0)
    (hH : simpleAt (Rm m n r) z)
    (hA : simpleAt (Rm (m+1) n (r+1)) z)
    (hB : simpleAt (Rm m (n+1) (r-1)) z) :
    simpleAt (Rm (m+1) (n+1) r) z := by
  by_contra! h
  unfold simpleAt at h
  push_neg at h
  exact jet3_product_impossible hA hB (masudaDiagonal_jet3 hz h.1 h.2 hH).1

/-- A bad top-boundary member forces another bad member two units
higher in its generating parameter, if the adjacent lower total-size
and interior cells have no multiple roots. -/
theorem masudaBoundary_bad_shift {m : ℕ} {r z : ℂ} (hz:z≠0)
    (hF : ¬ simpleAt (Rm (m+1) 0 r) z)
    (hH : ∀ s : ℂ, simpleAt (Rm m 1 s) z)
    (hV : ∀ s : ℂ, simpleAt (Rm m 0 s) z) :
    ¬ simpleAt (Rm (m+1) 0 (r+2)) z := by
  unfold simpleAt at hF
  push_neg at hF
  have hJ := (masudaAnti_jet3 (m:=m) (n:=0) hz hF.1 hF.2 (hH r)).1
  have hU : ¬simpleAt (Rm (m+1) 1 (r+1)) z :=
    fun h=>jet3_product_impossible h (hV (r-1)) hJ
  unfold simpleAt at hU
  push_neg at hU
  have hJ2 := (masudaDiagonal_jet3 (m:=m) (n:=0) hz hU.1 hU.2 (hV (r+1))).1
  rw [show r+1+1=r+2 by ring,show r+1-1=r by ring] at hJ2
  exact fun h=>jet3_product_impossible h (hH r) hJ2
end
end LaguerreDiscriminant
