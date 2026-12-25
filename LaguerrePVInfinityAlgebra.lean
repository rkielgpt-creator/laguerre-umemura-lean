module
public import LaguerreUmemuraPVAlgebra
@[expose] public section
namespace LaguerreDiscriminant
noncomputable section
set_option maxHeartbeats 3000000

/-- Cleared exact infinity expansion of the Hamiltonian, retaining all
terms. All nonconstant terms in the correction vanish at infinity once
zL approaches D and zL' tends to zero. -/
theorem sigmaMobius_infinity {K : Type*} [Field K] [CharZero K]
    (z L L1 a b c D : K) (hm:2*L-1≠0) (hp:2*L+1≠0) :
    let q := (2*L+1)/(2*L-1)
    let q1 := -4*L1/(2*L-1)^2
    let G := (b+c)*q^2-(a+b+c-z)*q+a
    let p := (z*q1+G)/(2*q*(q-1)^2)
    let H := q*(q-1)^2*p^2-G*p+b*c*q
    let T := ((a-b+c)^2+2*D*(a-b-c)-D^2)/4
    let l := z*L
    let w := z*L1
    4*(1-4*L^2)*(H-(z^2/16-(a+b+c)*z/4+a*b)-T) =
      (l-D)*(2*(a-b-c)-l-D)+
      4*L^2*(l^2-2*l*(a-b-c)+a^2+2*a*b-2*a*c+(b-c)^2+4*T)+
      4*L*((b-c)^2-a^2)-4*w^2 := by
  dsimp
  have hq1 : (2*L+1)/(2*L-1)-1=2/(2*L-1) := by field_simp [hm];ring
  rw [hq1]
  generalize hA : 2*L-1=A at hm ⊢
  generalize hB : 2*L+1=B at hp ⊢
  field_simp [hm,hp]
  rw [←hA,←hB]
  ring
end
end LaguerreDiscriminant
