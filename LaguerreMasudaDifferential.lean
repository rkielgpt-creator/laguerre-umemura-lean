module
public import LaguerreWronskianGauge
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

/-- Magnitude and sign of the horizontal adjacent normalization ratio,
obtained by comparing the top coefficients of the third exact (4.6) equation. -/
theorem masudaL_horizontal_ratio (m n : ℕ) :
    (2*(m:ℂ)+3)*masudaL (m+2) n*masudaL m n =
      (1/2:ℂ)*masudaL (m+1) n^2 := by
  let F:=masudaPolynomial (m+1) (n+1) (-2)
  let A:=masudaPolynomial (m+1) n 1
  let D:=masudaPolynomial (m+2) n 0
  let B:=masudaPolynomial m (n+1) (-1)
  let G:=masudaPolynomial (m+1) n (-1)
  let H:=masudaPolynomial (m+1) (n+1) 0
  let Xh:=Polynomial.C (1/2:ℂ)*Polynomial.X
  let k:=2*(m:ℂ)+3
  have hh : Xh*F*A = Polynomial.C k*D*B-Polynomial.C ((m:ℂ)-(n:ℂ))*G*H := by
    simpa [Xh,F,A,D,B,G,H,k] using masudaPolynomial_bilinear_46_third m n 0
  have hF : F.natDegree=masudaD (m+1) (n+1) := masudaPolynomial_degree _ _ _
  have hA : A.natDegree=masudaD (m+1) n := masudaPolynomial_degree _ _ _
  have hD : D.natDegree=masudaD (m+2) n := masudaPolynomial_degree _ _ _
  have hB : B.natDegree=masudaD m (n+1) := masudaPolynomial_degree _ _ _
  have hG : G.natDegree=masudaD (m+1) n := masudaPolynomial_degree _ _ _
  have hH : H.natDegree=masudaD (m+1) (n+1) := masudaPolynomial_degree _ _ _
  have hn : k≠0 := by dsimp [k]; exact_mod_cast (by omega : 2*m+3≠0)
  have ht : Xh.natDegree=1 := by simp [Xh]
  have ht0 : Xh≠0 := by simp [Xh]
  have h1 : (Xh*F*A).natDegree=1+masudaD (m+1) (n+1)+masudaD (m+1) n := by
    rw [natDegree_mul (mul_ne_zero ht0 (masudaPolynomial_ne _ _ _)) (masudaPolynomial_ne _ _ _),
      natDegree_mul ht0 (masudaPolynomial_ne _ _ _),ht,hF,hA]
  have h2 : (Polynomial.C k*D*B).natDegree=masudaD (m+2) n+masudaD m (n+1) := by
    rw [natDegree_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hn) (masudaPolynomial_ne _ _ _)) (masudaPolynomial_ne _ _ _),
      natDegree_C_mul hn,hD,hB]
  have h3 : (Polynomial.C ((m:ℂ)-(n:ℂ))*G*H).natDegree≤masudaD (m+1) n+masudaD (m+1) (n+1) := by
    apply natDegree_mul_le.trans
    exact add_le_add (by rw [←hG]; exact natDegree_C_mul_le _ _) (by rw [hH])
  have hs:=masudaD_switch1 n m
  have hsym (i j : ℕ) : masudaD i j=masudaD j i := by simp [masudaD,Nat.add_comm]
  rw [hsym n (m+2),hsym (n+1) m,hsym n (m+1),hsym (n+1) (m+1)] at hs
  have hd : (Polynomial.C ((m:ℂ)-(n:ℂ))*G*H).natDegree<(Polynomial.C k*D*B).natDegree := by rw [h2,hs]; omega
  have eq : (Xh*F*A).leadingCoeff=(Polynomial.C k*D*B).leadingCoeff := by
    rw [hh]
    exact leadingCoeff_sub_of_degree_lt (degree_lt_degree hd)
  have hcoef : (1/2:ℂ)*masudaL (m+1) (n+1)*masudaL (m+1) n =
      (2*(m:ℂ)+3)*masudaL (m+2) n*masudaL m (n+1) := by
    simpa only [Xh,F,A,D,B,k,leadingCoeff_mul,masudaPolynomial_leading,masudaL,leadingCoeff_C,leadingCoeff_X,mul_one] using eq
  have hsq:masudaL (m+1) (n+1)*masudaL m n =
      masudaL m (n+1)*masudaL (m+1) n := masudaSquare_all m n
  apply mul_right_cancel₀ (masudaL_ne m (n+1))
  linear_combination -(masudaL m n)*hcoef+(1/2:ℂ)*masudaL (m+1) n*hsq

theorem masudaPolynomial_hirota_11a (m n : ℕ) (r : ℂ) :
    (masudaPolynomial (m+2) n r).derivative*masudaPolynomial m n r-
      masudaPolynomial (m+2) n r*(masudaPolynomial m n r).derivative =
      Polynomial.C (1/2:ℂ)*masudaPolynomial (m+1) n (r-1)*masudaPolynomial (m+1) n (r+1) := by
  let a:ℂ := -r-((m+n+2:ℕ):ℂ)
  have h:=umemura_hirota_11a m n a
  have hnorm:=congrArg Polynomial.C (masudaL_horizontal_ratio m n)
  simp only [map_mul,map_pow] at hnorm
  unfold masudaPolynomial
  change (Polynomial.C (masudaL (m+2) n)*_).derivative*(Polynomial.C (masudaL m n)*_)-
      (Polynomial.C (masudaL (m+2) n)*_)*(Polynomial.C (masudaL m n)*_).derivative =
      Polynomial.C (1/2:ℂ)*(Polynomial.C (masudaL (m+1) n)*_)*(Polynomial.C (masudaL (m+1) n)*_)
  have h1 : -r-((m+2+n:ℕ):ℂ)=a := by dsimp [a]; push_cast; ring
  have h2 : -r-((m+n:ℕ):ℂ)=a+2 := by dsimp [a]; push_cast; ring
  have h3 : -(r-1)-((m+1+n:ℕ):ℂ)=a+2 := by dsimp [a]; push_cast; ring
  have h4 : -(r+1)-((m+1+n:ℕ):ℂ)=a := by dsimp [a]; push_cast; ring
  rw [h1,h2,h3,h4]
  simp only [Polynomial.derivative_C_mul]
  linear_combination Polynomial.C (masudaL (m+2) n)*Polynomial.C (masudaL m n)*h+
    hnorm*umemura (m+1) n a*umemura (m+1) n (a+2)

theorem masudaPolynomial_hirota_9a (m n : ℕ) (r : ℂ) :
    4*((masudaPolynomial (m+1) n r).derivative*masudaPolynomial m (n+1) r-
      masudaPolynomial (m+1) n r*(masudaPolynomial m (n+1) r).derivative) =
      masudaPolynomial (m+1) (n+1) (r+1)*masudaPolynomial m n (r-1)-
      masudaPolynomial (m+1) (n+1) (r-1)*masudaPolynomial m n (r+1) := by
  let a:ℂ := -r-((m+n+1:ℕ):ℂ)
  have h:=umemura_hirota_9a m n a
  have hs:=congrArg Polynomial.C (masudaSquare_all m n)
  change Polynomial.C (masudaL (m+1) (n+1)*masudaL m n)=
    Polynomial.C (masudaL m (n+1)*masudaL (m+1) n) at hs
  simp only [map_mul] at hs
  unfold masudaPolynomial
  change 4*((Polynomial.C (masudaL (m+1) n)*_).derivative*(Polynomial.C (masudaL m (n+1))*_)-
      (Polynomial.C (masudaL (m+1) n)*_)*(Polynomial.C (masudaL m (n+1))*_).derivative)=
      (Polynomial.C (masudaL (m+1) (n+1))*_)*(Polynomial.C (masudaL m n)*_)-
      (Polynomial.C (masudaL (m+1) (n+1))*_)*(Polynomial.C (masudaL m n)*_)
  have h1 : -r-((m+1+n:ℕ):ℂ)=a := by dsimp [a]; push_cast; ring
  have h2 : -r-((m+(n+1):ℕ):ℂ)=a := by dsimp [a]; push_cast; ring
  have h3 : -(r-1)-((m+1+(n+1):ℕ):ℂ)=a := by dsimp [a]; push_cast; ring
  have h4 : -(r+1)-((m+n:ℕ):ℂ)=a := by dsimp [a]; push_cast; ring
  have h5 : -(r+1)-((m+1+(n+1):ℕ):ℂ)=a-2 := by dsimp [a]; push_cast; ring
  have h6 : -(r-1)-((m+n:ℕ):ℂ)=a+2 := by dsimp [a]; push_cast; ring
  rw [h1,h2,h3,h4,h5,h6]
  simp only [Polynomial.derivative_C_mul]
  linear_combination Polynomial.C (masudaL m (n+1))*Polynomial.C (masudaL (m+1) n)*h-
    hs*(umemura (m+1) (n+1) (a-2)*umemura m n (a+2)-
      umemura (m+1) (n+1) a*umemura m n a)

/-- Companion raw bilinear derivative identity, using the same cross-product
differences as the discrete product relation, and the genuine seed identity. -/
theorem masudaPolynomial_hirota_9b (m n : ℕ) (r : ℂ) :
    4*((masudaPolynomial (m+1) (n+1) r).derivative*masudaPolynomial m n r-
      masudaPolynomial (m+1) (n+1) r*(masudaPolynomial m n r).derivative) =
      masudaPolynomial (m+1) n (r+1)*masudaPolynomial m (n+1) (r-1)-
      masudaPolynomial (m+1) n (r-1)*masudaPolynomial m (n+1) (r+1) := by
  have h11:=masudaPolynomial_hirota_11a m n r
  have h9:=masudaPolynomial_hirota_9a (m+1) n r
  have hm:=masudaPolynomial_cross_minus m n r
  have hp:=masudaPolynomial_cross_plus m n r
  have hc : (4:ℂ[X])*Polynomial.C (1/2:ℂ)=2 := by
    rw [←map_ofNat Polynomial.C,←map_mul]; norm_num [map_ofNat]
  apply mul_left_cancel₀ (masudaPolynomial_ne (m+2) n r)
  linear_combination 4*masudaPolynomial (m+1) (n+1) r*h11-masudaPolynomial m n r*h9-
    hp*masudaPolynomial (m+1) n (r-1)+hm*masudaPolynomial (m+1) n (r+1)+
    hc*masudaPolynomial (m+1) (n+1) r*masudaPolynomial (m+1) n (r-1)*masudaPolynomial (m+1) n (r+1)

theorem umemura_hirota_9b (m n : ℕ) (a : ℂ) :
    4*((umemura (m+1) (n+1) (a-1)).derivative*umemura m n (a+1)-
      umemura (m+1) (n+1) (a-1)*(umemura m n (a+1)).derivative) =
      umemura (m+1) n (a-1)*umemura m (n+1) (a+1)-
      umemura (m+1) n (a+1)*umemura m (n+1) (a-1) := by
  let r:ℂ := -a-((m+n+1:ℕ):ℂ)
  have h:=masudaPolynomial_hirota_9b m n r
  have hs:=congrArg Polynomial.C (masudaSquare_all m n)
  change Polynomial.C (masudaL (m+1) (n+1)*masudaL m n)=
    Polynomial.C (masudaL m (n+1)*masudaL (m+1) n) at hs
  simp only [map_mul] at hs
  unfold masudaPolynomial at h
  change 4*((Polynomial.C (masudaL (m+1) (n+1))*_).derivative*(Polynomial.C (masudaL m n)*_)-
      (Polynomial.C (masudaL (m+1) (n+1))*_)*(Polynomial.C (masudaL m n)*_).derivative)=
      (Polynomial.C (masudaL (m+1) n)*_)*(Polynomial.C (masudaL m (n+1))*_)-
      (Polynomial.C (masudaL (m+1) n)*_)*(Polynomial.C (masudaL m (n+1))*_) at h
  have h1 : -r-((m+1+(n+1):ℕ):ℂ)=a-1 := by dsimp [r]; push_cast; ring
  have h2 : -r-((m+n:ℕ):ℂ)=a+1 := by dsimp [r]; push_cast; ring
  have h3 : -(r-1)-((m+1+n:ℕ):ℂ)=a+1 := by dsimp [r]; push_cast; ring
  have h4 : -(r+1)-((m+(n+1):ℕ):ℂ)=a-1 := by dsimp [r]; push_cast; ring
  have h5 : -(r+1)-((m+1+n:ℕ):ℂ)=a-1 := by dsimp [r]; push_cast; ring
  have h6 : -(r-1)-((m+(n+1):ℕ):ℂ)=a+1 := by dsimp [r]; push_cast; ring
  rw [h1,h2,h3,h4,h5,h6] at h
  simp only [Polynomial.derivative_C_mul] at h
  apply mul_left_cancel₀ (mul_ne_zero (Polynomial.C_ne_zero.mpr (masudaL_ne (m+1) (n+1)))
    (Polynomial.C_ne_zero.mpr (masudaL_ne m n)))
  linear_combination h-hs*(umemura (m+1) n (a-1)*umemura m (n+1) (a+1)-
    umemura (m+1) n (a+1)*umemura m (n+1) (a-1))

end
end LaguerreDiscriminant
