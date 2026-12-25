module
public import LaguerreOddPrefix
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem odd_shift_laguerre (a D:ℕ) :
    shiftEuler (2*a+1) ((laguerre D (-(a:ℂ)-1/2)).comp halfSquare) =
      Polynomial.C (2*((D:ℂ)-a-1/2))*(laguerre D (-((a+1:ℕ):ℂ)-1/2)).comp halfSquare := by
  let α:ℂ:= -(a:ℂ)-1/2
  have h := laguerre_euler_shift D α
  have hc : (2*(a:ℂ)+1)=-2*α := by unfold α;ring
  rw [shiftEuler,euler_halfSquare]
  push_cast
  rw [hc]
  have he : (-(a:ℂ)-1/2)=α := rfl
  rw [he]
  have h' : euler (laguerre D α)=Polynomial.C ((D:ℂ)+α)*laguerre D (α-1)-Polynomial.C α*laguerre D α := by
    linear_combination h
  rw [h',Polynomial.sub_comp,Polynomial.mul_comp,Polynomial.C_comp,Polynomial.mul_comp,Polynomial.C_comp]
  have hh : α-1= -((a:ℂ)+1)-1/2 := by unfold α;ring
  rw [hh]
  apply Polynomial.funext
  intro x
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub]
  unfold α
  ring

theorem oddTransform_laguerre (r a D:ℕ) :
    ∃ c:ℂ,c≠0 ∧
      oddTransform r a ((laguerre D (-(a:ℂ)-1/2)).comp halfSquare)=
      Polynomial.C c*(laguerre D (-((a+r:ℕ):ℂ)-1/2)).comp halfSquare := by
  induction r generalizing a with
  | zero => exact ⟨1,one_ne_zero,by simp [oddTransform]⟩
  | succ r ih =>
    have hne : (2*((D:ℂ)-a-1/2))≠0 := by
      intro h
      have hh:=congrArg Complex.re h
      norm_num at hh
      have hcast : (2*(D:ℝ)-2*(a:ℝ)-1:ℝ)=0 := by linarith
      have hz : (2*(D:ℤ)-2*(a:ℤ)-1:ℤ)=0 := by exact_mod_cast hcast
      omega
    obtain ⟨c,hc,he⟩ := ih (a+1)
    refine ⟨2*((D:ℂ)-a-1/2)*c,mul_ne_zero hne hc,?_⟩
    rw [oddTransform,odd_shift_laguerre,oddTransform_C_mul,he,Polynomial.C_mul]
    rw [show a+1+r=a+(r+1) by omega]
    apply Polynomial.funext
    intro x
    simp only [Polynomial.eval_mul,Polynomial.eval_C]
    ring

end
end LaguerreDiscriminant
