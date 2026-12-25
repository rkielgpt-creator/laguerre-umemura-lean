module
public import LaguerreRecurrence
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Exp
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Finset
noncomputable section

theorem genBinom_eq_choose (a : ℂ) (n : ℕ) : genBinom a n=Ring.choose a n := by
  have h : (descPochhammer ℤ n).smeval a=∏ i∈range n, (a-(i:ℂ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [descPochhammer_succ_right,Polynomial.smeval_mul,ih,Finset.prod_range_succ]
      rw [←C_eq_natCast,Polynomial.smeval_sub,Polynomial.smeval_X,Polynomial.smeval_C]
      simp [mul_comm]
  rw [Ring.choose_eq_smul,h,genBinom,smul_eq_mul,div_eq_mul_inv,mul_comm]

/-- Scalar generating function for fixed upper Laguerre parameter. -/
def laguerreSeries (a z : ℂ) : PowerSeries ℂ :=
  PowerSeries.rescale (-z) (PowerSeries.exp ℂ) * PowerSeries.binomialSeries ℂ a

theorem laguerreSeries_coeff (a z : ℂ) (k : ℕ) :
    PowerSeries.coeff k (laguerreSeries a z)=(laguerre k (a-k)).eval z := by
  unfold laguerreSeries laguerre
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro q hq
  rw [PowerSeries.coeff_rescale,PowerSeries.coeff_exp,PowerSeries.binomialSeries_coeff,
      ←genBinom_eq_choose,Polynomial.eval_monomial]
  simp only [Algebra.smul_def,Algebra.algebraMap_self,_root_.map_div,map_one,map_natCast,mul_one,RingHom.id_apply]
  rw [show a-(k:ℂ)+k=a by ring,neg_eq_neg_one_mul,mul_pow]
  simp [div_eq_mul_inv] <;> ring

/-- Exact reciprocal of two fixed-upper-parameter Laguerre generating series. -/
theorem laguerreSeries_mul_neg (a z : ℂ) :
    laguerreSeries a z * laguerreSeries (-a) (-z)=1 := by
  unfold laguerreSeries
  rw [neg_neg]
  calc
    _ = (PowerSeries.rescale (-z) (PowerSeries.exp ℂ)*PowerSeries.rescale z (PowerSeries.exp ℂ))*
      (PowerSeries.binomialSeries ℂ a*PowerSeries.binomialSeries ℂ (-a)) := by ring
    _ = 1 := by
      rw [PowerSeries.exp_mul_exp_eq_exp_add,neg_add_cancel,PowerSeries.rescale_zero_apply,
        PowerSeries.constantCoeff_exp, map_one,one_mul,←PowerSeries.binomialSeries_add,
        add_neg_cancel,PowerSeries.binomialSeries_zero]

theorem laguerre_reciprocal_coeff (a z : ℂ) (k : ℕ) :
    ∑ q∈range (k+1), (laguerre q (a-q)).eval z *
      (laguerre (k-q) (-a-(k-q:ℕ))).eval (-z) = if k=0 then 1 else 0 := by
  have h := congrArg (PowerSeries.coeff k) (laguerreSeries_mul_neg a z)
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [laguerreSeries_coeff, PowerSeries.coeff_one] at h
  exact h

end
end LaguerreDiscriminant
