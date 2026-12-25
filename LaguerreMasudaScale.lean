module
public import LaguerreUmemuraHirota
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

def masudaL (m n : ℕ) : ℂ := (masudaBridgeFactor m n)⁻¹

theorem masudaL_ne (m n : ℕ) : masudaL m n≠0 := inv_ne_zero (masudaBridgeFactor_ne _ _)

theorem masudaPolynomial_ne (m n : ℕ) (r : ℂ) : masudaPolynomial m n r≠0 := by
  apply leadingCoeff_ne_zero.mp
  rw [masudaPolynomial_leading]
  exact masudaL_ne _ _

theorem masudaL_row_period_product (m n : ℕ) :
    masudaL (m+1) (n+2)*masudaL m n =
      masudaL m (n+2)*masudaL (m+1) n := by
  let A:=masudaPolynomial (m+1) (n+2) 1*masudaPolynomial m n 0
  let B:=masudaPolynomial m (n+2) 0*masudaPolynomial (m+1) n 1
  let Cc:=masudaPolynomial m (n+1) 1*masudaPolynomial (m+1) (n+1) 0
  have h : A=B+Cc := by simpa [A,B,Cc] using masudaPolynomial_bilinear_416 m n 0
  have ha : A.natDegree=masudaD (m+1) (n+2)+masudaD m n := by
    dsimp [A]
    rw [natDegree_mul (masudaPolynomial_ne _ _ _) (masudaPolynomial_ne _ _ _),masudaPolynomial_degree,masudaPolynomial_degree]
    rfl
  have hb : B.natDegree=masudaD m (n+2)+masudaD (m+1) n := by
    dsimp [B]
    rw [natDegree_mul (masudaPolynomial_ne _ _ _) (masudaPolynomial_ne _ _ _),masudaPolynomial_degree,masudaPolynomial_degree]
    rfl
  have hc : Cc.natDegree=masudaD m (n+1)+masudaD (m+1) (n+1) := by
    dsimp [Cc]
    rw [natDegree_mul (masudaPolynomial_ne _ _ _) (masudaPolynomial_ne _ _ _),masudaPolynomial_degree,masudaPolynomial_degree]
    rfl
  have hab : A.natDegree=B.natDegree := by rw [ha,hb,masudaD_switch1,masudaD_switch2]
  have hcb : Cc.natDegree<B.natDegree := by rw [hc,hb,masudaD_switch1]; omega
  have hl : A.leadingCoeff=B.leadingCoeff := by
    rw [h]
    exact Polynomial.leadingCoeff_add_of_degree_lt' (degree_lt_degree hcb)
  simpa [A,B,masudaL,leadingCoeff_mul,masudaPolynomial_leading] using hl

def masudaRatio (m n : ℕ) : ℂ := masudaL (m+1) n/masudaL m n

theorem masudaRatio_period (m n : ℕ) : masudaRatio m (n+2)=masudaRatio m n := by
  unfold masudaRatio
  apply (div_eq_div_iff (masudaL_ne _ _) (masudaL_ne _ _)).2
  rw [masudaL_row_period_product,mul_comm]

def masudaSquare (m n : ℕ) : Prop :=
  masudaL (m+1) (n+1)*masudaL m n=masudaL m (n+1)*masudaL (m+1) n

theorem masudaSquare_iff_ratio (m n : ℕ) :
    masudaSquare m n ↔ masudaRatio m (n+1)=masudaRatio m n := by
  rw [masudaSquare,masudaRatio,masudaRatio,div_eq_div_iff (masudaL_ne _ _) (masudaL_ne _ _),mul_comm (masudaL (m+1) n)]

theorem masudaSquare_next {m n : ℕ} (h : masudaSquare m n) : masudaSquare m (n+1) := by
  rw [masudaSquare_iff_ratio] at h ⊢
  rw [show n+1+1=n+2 by omega,masudaRatio_period,h]

theorem masudaD_square (m n : ℕ) :
    masudaD (m+1) (n+1)+masudaD m n=masudaD m (n+1)+masudaD (m+1) n := by
  have h1:=masudaD_twice (m+1) (n+1)
  have h2:=masudaD_twice m n
  have h3:=masudaD_twice m (n+1)
  have h4:=masudaD_twice (m+1) n
  nlinarith

theorem masudaL_exchange (m n : ℕ) : masudaL m n=masudaL n m*(-1:ℂ)^(masudaD m n) := by
  exact (masudaBridgeFactor_parity m n).symm

theorem masudaSquare_symm {m n : ℕ} (h : masudaSquare n m) : masudaSquare m n := by
  unfold masudaSquare at h ⊢
  rw [masudaL_exchange (m+1) (n+1),masudaL_exchange m n,
    masudaL_exchange m (n+1),masudaL_exchange (m+1) n]
  have hs : (-1:ℂ)^(masudaD (m+1) (n+1))*(-1)^(masudaD m n) =
      (-1:ℂ)^(masudaD m (n+1))*(-1)^(masudaD (m+1) n) := by
    rw [←pow_add,←pow_add,masudaD_square]
  calc
    _ = (masudaL (n+1) (m+1)*masudaL n m)*
      ((-1:ℂ)^(masudaD (m+1) (n+1))*(-1)^(masudaD m n)) := by ring
    _ = _ := by rw [h,hs]; ring

theorem masudaPolynomial_00 (r : ℂ) : masudaPolynomial 0 0 r=1 := by
  apply Polynomial.funext
  intro z
  rw [masudaPolynomial_eval]
  simp [masudaMatrix]

theorem masudaPolynomial_10 (r : ℂ) : masudaPolynomial 1 0 r=Polynomial.C r+Polynomial.C (1/2:ℂ)*Polynomial.X := by
  apply Polynomial.funext
  intro z
  rw [masudaPolynomial_eval,Matrix.det_fin_one]
  simp [masudaMatrix,signedLaguerre,laguerre,genBinom,Finset.sum_range_succ,Finset.prod_range_succ]
  ring

theorem masudaPolynomial_01 (r : ℂ) : masudaPolynomial 0 1 r=Polynomial.C r-Polynomial.C (1/2:ℂ)*Polynomial.X := by
  apply Polynomial.funext
  intro z
  have h:=masudaPolynomial_exchange 1 0 r (-z)
  rw [neg_neg,masudaPolynomial_10] at h
  simp at h ⊢
  linear_combination h

theorem masudaPolynomial_11 (r : ℂ) :
    masudaPolynomial 1 1 r=Polynomial.C (r^2-1)-Polynomial.C (1/4:ℂ)*Polynomial.X^2 := by
  apply Polynomial.funext
  intro z
  rw [masudaPolynomial_eval,Matrix.det_fin_two]
  norm_num [masudaMatrix,signedLaguerre,laguerre,genBinom,Finset.sum_range_succ,Finset.prod_range_succ]
  ring

theorem masudaSquare_zero : masudaSquare 0 0 := by
  unfold masudaSquare
  have h00:=congrArg Polynomial.leadingCoeff (masudaPolynomial_00 0)
  have h10:=congrArg Polynomial.leadingCoeff (masudaPolynomial_10 0)
  have h01:=congrArg Polynomial.leadingCoeff (masudaPolynomial_01 0)
  have h11:=congrArg Polynomial.leadingCoeff (masudaPolynomial_11 0)
  rw [masudaPolynomial_leading] at h00 h10 h01 h11
  change masudaL 0 0=_ at h00
  change masudaL 1 0=_ at h10
  change masudaL 0 1=_ at h01
  change masudaL 1 1=_ at h11
  have h11' : (Polynomial.C ((0:ℂ)^2-1)-Polynomial.C (1/4:ℂ)*Polynomial.X^2).leadingCoeff=-(1/4:ℂ) := by
    rw [Polynomial.leadingCoeff_sub_of_degree_lt']
    · simp [leadingCoeff_mul,leadingCoeff_pow]
    · rw [degree_C_mul (by norm_num),degree_pow,degree_X]
      simp
  rw [h11'] at h11
  change masudaL 1 1*masudaL 0 0=masudaL 0 1*masudaL 1 0
  rw [h00,h10,h01,h11]
  norm_num [leadingCoeff_mul]

theorem masudaSquare_all (m n : ℕ) : masudaSquare m n := by
  have h : ∀ j,masudaSquare 0 j := by
    intro j
    induction j with
    | zero=>exact masudaSquare_zero
    | succ j ih=>exact masudaSquare_next ih
  have h0 : masudaSquare m 0 := masudaSquare_symm (h m)
  induction n with
  | zero=>exact h0
  | succ n ih=>exact masudaSquare_next ih

theorem masudaPolynomial_product_10a (m n : ℕ) (r : ℂ) :
    2*masudaPolynomial (m+1) n r*masudaPolynomial m (n+1) r =
      masudaPolynomial (m+1) (n+1) (r-1)*masudaPolynomial m n (r+1)+
      masudaPolynomial (m+1) (n+1) (r+1)*masudaPolynomial m n (r-1) := by
  let a : ℂ := -r-((m+n+1:ℕ):ℂ)
  have h:=umemura_product_10a m n a
  have hs:=congrArg Polynomial.C (masudaSquare_all m n)
  change Polynomial.C (masudaL (m+1) (n+1)*masudaL m n)=
    Polynomial.C (masudaL m (n+1)*masudaL (m+1) n) at hs
  simp only [map_mul] at hs
  unfold masudaPolynomial
  change 2*(Polynomial.C (masudaL (m+1) n)*_)*(Polynomial.C (masudaL m (n+1))*_) =
      (Polynomial.C (masudaL (m+1) (n+1))*_)*(Polynomial.C (masudaL m n)*_)+
      (Polynomial.C (masudaL (m+1) (n+1))*_)*(Polynomial.C (masudaL m n)*_)
  have h1 : -r-(((m+1)+n:ℕ):ℂ)=a := by dsimp [a]; push_cast; ring
  have h2 : -r-((m+(n+1):ℕ):ℂ)=a := by dsimp [a]; push_cast; ring
  have h3 : -(r-1)-((m+1+(n+1):ℕ):ℂ)=a := by dsimp [a]; push_cast; ring
  have h4 : -(r+1)-((m+n:ℕ):ℂ)=a := by dsimp [a]; push_cast; ring
  have h5 : -(r+1)-((m+1+(n+1):ℕ):ℂ)=a-2 := by dsimp [a]; push_cast; ring
  have h6 : -(r-1)-((m+n:ℕ):ℂ)=a+2 := by dsimp [a]; push_cast; ring
  rw [h1,h2,h3,h4,h5,h6]
  linear_combination Polynomial.C (masudaL m (n+1))*Polynomial.C (masudaL (m+1) n)*h-
    hs*(umemura (m+1) (n+1) a*umemura m n a+
      umemura (m+1) (n+1) (a-2)*umemura m n (a+2))

theorem masudaPolynomial_cross_minus (m n : ℕ) (r : ℂ) :
    masudaPolynomial (m+2) (n+1) (r-1)*masudaPolynomial m n r =
      masudaPolynomial (m+2) n r*masudaPolynomial m (n+1) (r-1)-
      masudaPolynomial (m+1) n (r-1)*masudaPolynomial (m+1) (n+1) r := by
  have h3:=masudaPolynomial_bilinear_46_third m n r
  have h4:=masudaPolynomial_bilinear_46_fourth m n r
  have hc : Polynomial.C (r+(m:ℂ)-(n:ℂ))-Polynomial.C (r-(m:ℂ)-(n:ℂ)-3)=
      Polynomial.C (2*(m:ℂ)+3) := by rw [←map_sub]; congr 1; ring
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (show (2*(m:ℂ)+3)≠0 by
    exact_mod_cast (by omega : 2*m+3≠0)))
  linear_combination h3-h4-hc*masudaPolynomial (m+1) n (r-1)*masudaPolynomial (m+1) (n+1) r

theorem masudaPolynomial_cross_plus (m n : ℕ) (r : ℂ) :
    masudaPolynomial (m+2) (n+1) (r+1)*masudaPolynomial m n r =
      masudaPolynomial (m+2) n r*masudaPolynomial m (n+1) (r+1)+
      masudaPolynomial (m+1) n (r+1)*masudaPolynomial (m+1) (n+1) r := by
  have h7:=masudaPolynomial_bilinear_46_seventh m n (r+2)
  have h8:=masudaPolynomial_bilinear_46_eighth m n (r+2)
  rw [show r+2-2=r by ring,show r+2-1=r+1 by ring,show r+2-3=r-1 by ring,
    show r+2-(m:ℂ)+(n:ℂ)-2=r-m+n by ring] at h7
  rw [show r+2-2=r by ring,show r+2-1=r+1 by ring,show r+2-3=r-1 by ring,
    show r+2+(m:ℂ)+(n:ℂ)+1=r+m+n+3 by ring] at h8
  have hc : Polynomial.C (r+(m:ℂ)+(n:ℂ)+3)-Polynomial.C (r-(m:ℂ)+(n:ℂ))=
      Polynomial.C (2*(m:ℂ)+3) := by rw [←map_sub]; congr 1; ring
  apply mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (show (2*(m:ℂ)+3)≠0 by
    exact_mod_cast (by omega : 2*m+3≠0)))
  linear_combination h7-h8+hc*masudaPolynomial (m+1) n (r+1)*masudaPolynomial (m+1) (n+1) r

/-- The companion discrete product identity, obtained by two exact
difference relations and the adjacent-cell product identity. -/
theorem masudaPolynomial_product_10b (m n : ℕ) (r : ℂ) :
    2*masudaPolynomial (m+1) (n+1) r*masudaPolynomial m n r =
      masudaPolynomial (m+1) n (r-1)*masudaPolynomial m (n+1) (r+1)+
      masudaPolynomial (m+1) n (r+1)*masudaPolynomial m (n+1) (r-1) := by
  have h:=masudaPolynomial_product_10a (m+1) n r
  have hm:=masudaPolynomial_cross_minus m n r
  have hp:=masudaPolynomial_cross_plus m n r
  apply mul_left_cancel₀ (masudaPolynomial_ne (m+2) n r)
  linear_combination masudaPolynomial m n r*h+
    hm*masudaPolynomial (m+1) n (r+1)+hp*masudaPolynomial (m+1) n (r-1)

theorem umemura_product_10b (m n : ℕ) (a : ℂ) :
    2*umemura (m+1) (n+1) (a-1)*umemura m n (a+1) =
      umemura (m+1) n (a+1)*umemura m (n+1) (a-1)+
      umemura (m+1) n (a-1)*umemura m (n+1) (a+1) := by
  let r : ℂ := -a-((m+n+1:ℕ):ℂ)
  have h:=masudaPolynomial_product_10b m n r
  have hs:=congrArg Polynomial.C (masudaSquare_all m n)
  change Polynomial.C (masudaL (m+1) (n+1)*masudaL m n)=
    Polynomial.C (masudaL m (n+1)*masudaL (m+1) n) at hs
  simp only [map_mul] at hs
  unfold masudaPolynomial at h
  change 2*(Polynomial.C (masudaL (m+1) (n+1))*_)*(Polynomial.C (masudaL m n)*_) =
      (Polynomial.C (masudaL (m+1) n)*_)*(Polynomial.C (masudaL m (n+1))*_)+
      (Polynomial.C (masudaL (m+1) n)*_)*(Polynomial.C (masudaL m (n+1))*_) at h
  have h1 : -r-(((m+1)+(n+1):ℕ):ℂ)=a-1 := by dsimp [r]; push_cast; ring
  have h2 : -r-((m+n:ℕ):ℂ)=a+1 := by dsimp [r]; push_cast; ring
  have h3 : -(r-1)-(((m+1)+n:ℕ):ℂ)=a+1 := by dsimp [r]; push_cast; ring
  have h4 : -(r+1)-((m+(n+1):ℕ):ℂ)=a-1 := by dsimp [r]; push_cast; ring
  have h5 : -(r+1)-(((m+1)+n:ℕ):ℂ)=a-1 := by dsimp [r]; push_cast; ring
  have h6 : -(r-1)-((m+(n+1):ℕ):ℂ)=a+1 := by dsimp [r]; push_cast; ring
  rw [h1,h2,h3,h4,h5,h6] at h
  apply mul_left_cancel₀ (mul_ne_zero (Polynomial.C_ne_zero.mpr (masudaL_ne (m+1) (n+1)))
    (Polynomial.C_ne_zero.mpr (masudaL_ne m n)))
  linear_combination h-hs*(
    umemura (m+1) n (a+1)*umemura m (n+1) (a-1)+
    umemura (m+1) n (a-1)*umemura m (n+1) (a+1))

end
end LaguerreDiscriminant
