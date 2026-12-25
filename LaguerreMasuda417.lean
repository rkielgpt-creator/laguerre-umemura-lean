module
public import LaguerreMasudaMinorTwo
public import LaguerreMasudaContinuity
public import LaguerreMasudaBridge
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset Set
noncomputable section

def masuda417L (m n : ℕ) (a z : ℂ) : ℂ :=
    (z/2)*(masudaMatrix (m+1) (n+1) (a+2) z).det*
      (masudaMatrix m (n+1) (a-1) z).det

def masuda417R (m n : ℕ) (a z : ℂ) : ℂ :=
      -(2*(n:ℂ)+3)*(masudaMatrix m (n+2) a z).det*
        (masudaMatrix (m+1) n (a+1) z).det+
      (a+(m:ℂ)-(n:ℂ)+1)*(masudaMatrix m (n+1) (a+1) z).det*
        (masudaMatrix (m+1) (n+1) a z).det

theorem masuda417L_continuous {X : Type*} [TopologicalSpace X] (a z : X→ℂ)
    (ha : Continuous a) (hz : Continuous z) (m n : ℕ) :
    Continuous (fun x=>masuda417L m n (a x) (z x)) := by
  unfold masuda417L
  exact ((hz.div_const 2).mul (masuda_det_continuous _ z (ha.add continuous_const) hz _ _)).mul
    (masuda_det_continuous _ z (ha.sub continuous_const) hz _ _)

theorem masuda417R_continuous {X : Type*} [TopologicalSpace X] (a z : X→ℂ)
    (ha : Continuous a) (hz : Continuous z) (m n : ℕ) :
    Continuous (fun x=>masuda417R m n (a x) (z x)) := by
  unfold masuda417R
  apply Continuous.add
  · exact (continuous_const.mul (masuda_det_continuous a z ha hz _ _)).mul
      (masuda_det_continuous _ z (ha.add continuous_const) hz _ _)
  · exact ((((ha.add continuous_const).sub continuous_const).add continuous_const).mul
      (masuda_det_continuous _ z (ha.add continuous_const) hz _ _)).mul
      (masuda_det_continuous a z ha hz _ _)

theorem masuda417_nonreal (m n : ℕ) (a z : ℂ) (ha : a.im≠0) :
    masuda417L m n a z = masuda417R m n a z := by
  have he : (fun z=>masuda417L m n a z)=(fun z=>masuda417R m n a z) := by
    apply Continuous.ext_on (dense_compl_singleton (0:ℂ))
      (masuda417L_continuous _ id continuous_const continuous_id m n)
      (masuda417R_continuous _ id continuous_const continuous_id m n)
    intro b hb
    have h0 : b≠0 := hb
    have hw := masudaB7Weights_nonreal (m+1) (n+1) (a+2) (by simpa using ha)
    have ht := masudaB7Weights_nonreal m (n+1) (a+1) (by simpa using ha)
    have hb := masudaB7Weights_nonreal (m+1) n (a+1) (by simpa using ha)
    exact masuda_bilinear_417_generic m n a b h0 hw ht hb
  exact congrFun he z

/-- Exact second universal-character bilinear relation, Masuda (4.17).
The exceptional parameters and zero argument are included by continuity. -/
theorem masuda_bilinear_417 (m n : ℕ) (a z : ℂ) :
    (z/2)*(masudaMatrix (m+1) (n+1) (a+2) z).det*
      (masudaMatrix m (n+1) (a-1) z).det =
      -(2*(n:ℂ)+3)*(masudaMatrix m (n+2) a z).det*
        (masudaMatrix (m+1) n (a+1) z).det+
      (a+(m:ℂ)-(n:ℂ)+1)*(masudaMatrix m (n+1) (a+1) z).det*
        (masudaMatrix (m+1) (n+1) a z).det := by
  have he : (fun a=>masuda417L m n a z)=(fun a=>masuda417R m n a z) := by
    apply Continuous.ext_on dense_nonreal_complex
      (masuda417L_continuous id _ continuous_id continuous_const m n)
      (masuda417R_continuous id _ continuous_id continuous_const m n)
    intro b hb
    exact masuda417_nonreal m n b z hb
  exact congrFun he a

theorem masudaPolynomial_bilinear_417 (m n : ℕ) (r : ℂ) :
    (Polynomial.C (1/2:ℂ)*Polynomial.X)*masudaPolynomial (m+1) (n+1) (r+2)*
      masudaPolynomial m (n+1) (r-1) =
      Polynomial.C (-(2*(n:ℂ)+3))*masudaPolynomial m (n+2) r*
        masudaPolynomial (m+1) n (r+1)+
      Polynomial.C (r+(m:ℂ)-(n:ℂ))*masudaPolynomial m (n+1) (r+1)*
        masudaPolynomial (m+1) (n+1) r := by
  apply Polynomial.funext
  intro z
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_X,masudaPolynomial_eval]
  have h:=masuda_bilinear_417 m n (r-1) z
  rw [show r-1+2=r+1 by ring,show r-1+1=r by ring,
    show r-1+(m:ℂ)-(n:ℂ)+1=r+m-n by ring] at h
  rw [show r+2-1=r+1 by ring,show r+1-1=r by ring]
  linear_combination h

/-- The first of Masuda (4.6), obtained without new hypotheses from
the two determinant bilinear relations. -/
theorem masudaPolynomial_bilinear_46_first (m n : ℕ) (r : ℂ) :
    (Polynomial.C (1/2:ℂ)*Polynomial.X)*masudaPolynomial (m+1) (n+1) (r+2)*
      masudaPolynomial m (n+1) (r-1) =
      Polynomial.C (-(2*(n:ℂ)+3))*masudaPolynomial (m+1) (n+2) (r+1)*
        masudaPolynomial m n r+
      Polynomial.C (r+(m:ℂ)+(n:ℂ)+3)*masudaPolynomial m (n+1) (r+1)*
        masudaPolynomial (m+1) (n+1) r := by
  have h1:=masudaPolynomial_bilinear_416 m n r
  have h2:=masudaPolynomial_bilinear_417 m n r
  have hC : Polynomial.C (r+(m:ℂ)+(n:ℂ)+3)=
      Polynomial.C (r+(m:ℂ)-(n:ℂ))-Polynomial.C (-(2*(n:ℂ)+3)) := by
    rw [←map_sub]
    congr 1
    ring
  rw [hC]
  linear_combination h2-Polynomial.C (-(2*(n:ℂ)+3))*h1

end
end LaguerreDiscriminant
