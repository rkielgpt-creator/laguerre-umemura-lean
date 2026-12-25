module
public import LaguerreOddTransform
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem prefixRowExponent_closed (n r:ℕ) : prefixRowExponent n r=r*n+tri r := by
  unfold prefixRowExponent
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Finset.sum_range_id]
  rfl

theorem tri_twice_add (r:ℕ) : 2*tri r+r=r*r := by
  induction r with
  | zero => simp [tri]
  | succ r ih =>
    rw [tri_succ]
    nlinarith

theorem prefixOddExponent_zero (r:ℕ) : prefixOddExponent 0 r=r*r := by
  unfold prefixOddExponent
  simp only [zero_add,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one]
  rw [←Finset.mul_sum,Finset.sum_range_id]
  exact tri_twice_add r

theorem mixed_exponent_identity (n k:ℕ) :
    prefixOddExponent 0 (n+k)+(∑ i:Fin n,i.val)=prefixRowExponent n (n+k)+tri (k+1) := by
  rw [prefixOddExponent_zero,prefixRowExponent_closed,Fin.sum_univ_eq_sum_range (fun i=>i),
    Finset.sum_range_id,show n*(n-1)/2=tri n by rfl,tri_add,tri_succ]
  have h1:=tri_twice_add n
  have h2:=tri_twice_add k
  nlinarith

/-- Remove the entire odd staircase monomial basis. For n even-ladder
columns and n+k odd-prefix columns, the residual factor is the actual
Laguerre ladder with half-integer parameter -(n+k)-1/2. -/
theorem mixed_monomial_identity (M n k:ℕ) :
    ∃ c:ℂ,c≠0 ∧
    (wronskianMatrix (oddPrefix (fun j:Fin n=>(laguerre (M+j.val) (-1/2)).comp halfSquare) (n+k) 0)).det=
      Polynomial.C c*X^(tri (k+1))*(laguerreLadder M n (-((n+k:ℕ):ℂ)-1/2)).comp halfSquare := by
  classical
  let r:=n+k
  let p:Fin n→ℂ[X]:=fun j=>(laguerre (M+j.val) (-1/2)).comp halfSquare
  let a:ℂ:= -(r:ℂ)-1/2
  obtain ⟨c,hc,he⟩ := oddPrefix_eliminate p r 0
  have hcol (j:Fin n) := oddTransform_laguerre r 0 (M+j.val)
  choose b hb hb' using hcol
  have htrans : (fun j=>oddTransform r 0 (p j))=fun j:Fin n=>Polynomial.C (b j)*(laguerre (M+j.val) a).comp halfSquare := by
    funext j
    simpa [p,a,show (-1/2:ℂ)=-(2:ℂ)⁻¹ by ring] using hb' j
  let B:=∏ j:Fin n,b j
  have hB:B≠0 := Finset.prod_ne_zero_iff.mpr (fun j _=>hb j)
  rw [htrans,wronskian_C_mul,wronskian_comp,halfSquare_derivative] at he
  change X^(prefixRowExponent n r)*(wronskianMatrix (oddPrefix p r 0)).det=
    Polynomial.C c*X^(prefixOddExponent 0 r)*(Polynomial.C B*(X^(∑ i:Fin n,i.val)*(laguerreLadder M n a).comp halfSquare)) at he
  refine ⟨c*B,mul_ne_zero hc hB,?_⟩
  have hX : (X:ℂ[X])^(prefixRowExponent n r)≠0 := pow_ne_zero _ Polynomial.X_ne_zero
  apply mul_left_cancel₀ hX
  change X^(prefixRowExponent n r)*(wronskianMatrix (oddPrefix p r 0)).det=
    X^(prefixRowExponent n r)*(Polynomial.C (c*B)*X^(tri (k+1))*(laguerreLadder M n a).comp halfSquare)
  rw [he,Polynomial.C_mul]
  have hpow : (X:ℂ[X])^(prefixOddExponent 0 r)*X^(∑ i:Fin n,i.val)=
      X^(prefixRowExponent n r)*X^(tri (k+1)) := by
    rw [←pow_add,←pow_add]
    exact congrArg (fun s:ℕ=>(X:ℂ[X])^s) (mixed_exponent_identity n k)
  calc
    _ = Polynomial.C c*Polynomial.C B*(X^(prefixOddExponent 0 r)*X^(∑ i:Fin n,i.val))*(laguerreLadder M n a).comp halfSquare := by ring
    _ = _ := by rw [hpow];ring

end
end LaguerreDiscriminant
