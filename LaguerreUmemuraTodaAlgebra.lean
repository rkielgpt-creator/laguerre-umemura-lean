module
public import LaguerreUmemuraDetReflect
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial
noncomputable section

/-- The exact cleared logarithmic assembly used in Lemma 7.1 and 7.2,
written with independent values of a polynomial and its first two derivatives. -/
def todaMoment {R : Type*} [CommRing R] (t U U1 U2 V V1 V2 : R) : R :=
  t*(U2*U-U1^2)*V^2 + U1*U*V^2 + t*(V2*V-V1^2)*U^2 + V1*V*U^2

def todaWronskian {R : Type*} [CommRing R] (U U1 V V1 : R) : R := U1*V-U*V1

def todaBilinear {R : Type*} [CommRing R] (t d U U1 U2 V V1 V2 : R) : R :=
  t*(U2*V-2*U1*V1+U*V2)+(U1*V+U*V1)-d*(U1*V-U*V1)

theorem todaMoment_eq {R : Type*} [CommRing R] (t d U U1 U2 V V1 V2 : R) :
    U*V*todaBilinear t d U U1 U2 V V1 V2 =
      todaMoment t U U1 U2 V V1 V2-d*todaWronskian U U1 V V1*U*V+
        t*(todaWronskian U U1 V V1)^2 := by
  unfold todaMoment todaBilinear todaWronskian
  ring

theorem todaAssembly_diagonal {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (t s m n U U1 U2 V V1 V2 a ap b w k h P Q : R)
    (hU : U≠0) (hV : V≠0)
    (h8 : 4*V*P=t*ap*k+2*(2*s-2*m-1)*a*U)
    (h9 : 4*U*Q=t*h*ap-2*(2*s+2*n-1)*a*V)
    (h10 : 2*a*b=k*V+h*U)
    (hW : 4*todaWronskian U U1 V V1=ap*b-a*w)
    (hUV : 2*U*V=ap*b+a*w)
    (hToda : 2*w*(P*V^2+Q*U^2) =
      4*todaMoment t U U1 U2 V V1 V2+(t-2*(m+n))*U^2*V^2) :
    todaBilinear t (m+n) U U1 U2 V V1 V2=0 := by
  let W := todaWronskian U U1 V V1
  let A := todaMoment t U U1 U2 V V1 V2
  change 4*W=ap*b-a*w at hW
  change 2*w*(P*V^2+Q*U^2)=4*A+(t-2*(m+n))*U^2*V^2 at hToda
  have h11 : 4*(P*V^2+Q*U^2)=2*t*ap*b*a-4*(m+n)*a*U*V := by
    linear_combination V*h8+U*h9-t*ap*h10
  have hX : ap*b=U*V+2*W := by
    apply mul_left_cancel₀ (show (2:R)≠0 by norm_num)
    linear_combination -hUV-hW
  have hY : a*w=U*V-2*W := by
    apply mul_left_cancel₀ (show (2:R)≠0 by norm_num)
    linear_combination -hUV+hW
  have h13 : 4*w*(P*V^2+Q*U^2)=
      2*t*(ap*b)*(a*w)-4*(m+n)*(a*w)*U*V := by linear_combination w*h11
  rw [hX,hY] at h13
  have hA8 : 8*(A-(m+n)*W*U*V+t*W^2)=0 := by
    linear_combination h13-hToda*2
  have hA : A-(m+n)*W*U*V+t*W^2=0 :=
    (mul_eq_zero.mp hA8).resolve_left (by norm_num)
  apply mul_left_cancel₀ (mul_ne_zero hU hV)
  rw [mul_zero,todaMoment_eq]
  exact hA

/-- Cleared five-term assembly of the anti-diagonal Toda identity. The input
equalities are the literature identities as transcribed in (7.19)-(7.23). -/
theorem todaAssembly_antidiagonal {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    (t s m n A A1 A2 D D1 D2 U Up V Vp b Ao Dp P X Y : R)
    (hA : A≠0) (hD : D≠0)
    (h19 : 4*P*V=t*b*Up-2*(2*s+2*n+1)*D*U)
    (h20 : 4*Vp*P=t*U*Dp-2*(2*s-2*m+1)*Up*D)
    (h21 : 4*A*Y=t*U*Dp-4*(s-m+n+1)*Up*D)
    (h22 : 4*X*D=t*Up*Ao+4*(s-m+n)*U*A)
    (h23 : A*b+Ao*D=2*U*V)
    (hW : 4*todaWronskian A A1 D D1=Up*V-U*Vp)
    (hAD : 2*A*D=Up*V+U*Vp)
    (hToda : 2*X*Vp*D^2+2*Y*V*A^2 =
       4*todaMoment t A A1 A2 D D1 D2+(t-2*(m+n+1))*A^2*D^2) :
    todaBilinear t (m-n) A A1 A2 D D1 D2=0 := by
  let W:=todaWronskian A A1 D D1
  let Z:=todaMoment t A A1 A2 D D1 D2
  change 4*W=Up*V-U*Vp at hW
  change 2*X*Vp*D^2+2*Y*V*A^2=4*Z+(t-2*(m+n+1))*A^2*D^2 at hToda
  have h18 : 2*X*Vp*D^2+2*Y*V*A^2 =
       t*U*Up*V*Vp-A*D*((2*n+1)*Up*V+(2*m+1)*U*Vp) := by
    apply mul_left_cancel₀ (show (2:R)≠0 by norm_num)
    linear_combination A*Vp*h19-A*V*h20+A*V*h21+D*Vp*h22+t*Up*Vp*h23
  have hP : Up*V=A*D+2*W := by
    apply mul_left_cancel₀ (show (2:R)≠0 by norm_num)
    linear_combination -hAD-hW
  have hQ : U*Vp=A*D-2*W := by
    apply mul_left_cancel₀ (show (2:R)≠0 by norm_num)
    linear_combination -hAD+hW
  rw [show t*U*Up*V*Vp=t*(Up*V)*(U*Vp) by ring,
    show (2*n+1)*Up*V=(2*n+1)*(Up*V) by ring,
    show (2*m+1)*U*Vp=(2*m+1)*(U*Vp) by ring,hP,hQ] at h18
  have hZ4 : 4*(Z-(m-n)*W*A*D+t*W^2)=0 := by
    linear_combination h18-hToda
  have hZ : Z-(m-n)*W*A*D+t*W^2=0 :=
    (mul_eq_zero.mp hZ4).resolve_left (by norm_num)
  apply mul_left_cancel₀ (mul_ne_zero hA hD)
  rw [mul_zero,todaMoment_eq]
  exact hZ

/-- Purely algebraic Möbius reduction of the Painlevé-V Hamiltonian derivative,
equation (7.29), without any claim that the substituted rational function solves
Painlevé V. -/
theorem sigmaMobius_derivative {K : Type*} [Field K] [CharZero K]
    (z L L1 ν1 ν2 ν3 : K) (hden : 2*L-1≠0) (hnum : 2*L+1≠0) :
    let S := ν1+ν2+ν3
    let q := (2*L+1)/(2*L-1)
    let q1 := -4*L1/(2*L-1)^2
    let G := (ν2+ν3)*q^2-(S-z)*q+ν1
    let p := (z*q1+G)/(2*q*(q-1)^2)
    (-q)*p = z/2*(L1-L^2)+(ν1-ν2-ν3)/2*L+z/8-S/4 := by
  dsimp
  have hq : (2*L+1)/(2*L-1)-1=2/(2*L-1) := by field_simp [hden]; ring
  rw [hq]
  field_simp [hden,hnum] <;> ring

/-- Equation (7.30) and its anti-diagonal version (7.35), as a general
cleared identity involving two functions and their first two derivatives. -/
theorem sigmaDerivative_gap {K : Type*} [Field K] [CharZero K]
    (z d S u u1 u2 v v1 v2 : K) (hu : u≠0) (hv : v≠0) :
    let L := u1/u-v1/v
    let L1 := u2/u-(u1/u)^2-v2/v+(v1/v)^2
    let sc1 := u1/u+z*(u2/u-(u1/u)^2)+z/8-S/4
    let sh1 := z/2*(L1-L^2)+(d+1)/2*L+z/8-S/4
    2*u^2*v*(sc1-sh1)=u*todaBilinear z d u u1 u2 v v1 v2 := by
  dsimp [todaBilinear]
  field_simp [hu,hv] <;> ring

end
end LaguerreDiscriminant
