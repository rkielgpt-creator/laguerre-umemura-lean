module
public import LaguerreUmemuraSeries
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

/-- Fixed-parameter contiguity of ordinary Laguerre generating series. -/
theorem ordinaryLaguerreSeries_shift (a z : ℂ) :
    ordinaryLaguerreSeries a z=(1-PowerSeries.X)*ordinaryLaguerreSeries (a+1) z := by
  rw [sub_mul,one_mul,←pow_one (PowerSeries.X : PowerSeries ℂ)]
  apply PowerSeries.ext
  intro k
  rw [map_sub,PowerSeries.coeff_X_pow_mul']
  simp only [ordinaryLaguerreSeries_coeff]
  cases k with
  | zero => norm_num [laguerre_zero_eval]
  | succ k =>
    rw [if_pos (by omega : 1≤k+1),Nat.add_sub_cancel]
    have h := congrArg (fun p : ℂ[X]=>p.eval z) (laguerre_param_shift k (a+1))
    rw [show a+1-1=a by ring,Polynomial.eval_sub] at h
    exact h

theorem ordinaryLaguerreSeries_diff_shift (a z : ℂ) :
    PowerSeries.derivative (ordinaryLaguerreSeries a z) =
      PowerSeries.C (a+1)*ordinaryLaguerreSeries (a+1) z-
      PowerSeries.C z*ordinaryLaguerreSeries (a+2) z := by
  let B : PowerSeries ℂ := 1-PowerSeries.X
  have hf : B*ordinaryLaguerreSeries (a+1) z=ordinaryLaguerreSeries a z :=
    (ordinaryLaguerreSeries_shift a z).symm
  have hg : B*ordinaryLaguerreSeries (a+2) z=ordinaryLaguerreSeries (a+1) z := by
    have h:=ordinaryLaguerreSeries_shift (a+1) z
    rw [show a+1+1=a+2 by ring] at h
    exact h.symm
  have hb : B≠0 := by
    intro h
    have hh:=congrArg (PowerSeries.constantCoeff (R:=ℂ)) h
    simp [B] at hh
  have h := ordinaryLaguerreSeries_ode a z
  change B^2*PowerSeries.derivative (ordinaryLaguerreSeries a z)=_ at h
  apply mul_left_cancel₀ (pow_ne_zero 2 hb)
  rw [h]
  calc
    _ = PowerSeries.C (a+1)*(B*ordinaryLaguerreSeries a z)
          - PowerSeries.C z*ordinaryLaguerreSeries a z := by
      simp only [B,map_sub]
      ring
    _ = PowerSeries.C (a+1)*(B*(B*ordinaryLaguerreSeries (a+1) z))
        - PowerSeries.C z*(B*(B*ordinaryLaguerreSeries (a+2) z)) := by
      rw [hf,hg,hf]
    _ = _ := by ring

/-- The all-degree recurrence (B.2) of Masuda, Ohta and Kajiwara,
with the exact ordinary Laguerre parameter convention. -/
theorem laguerre_diff_contiguity (a z : ℂ) (k : ℕ) :
    (k+1:ℂ)*(laguerre (k+1) a).eval z =
      (a+1)*(laguerre k (a+1)).eval z-z*(laguerre k (a+2)).eval z := by
  have h:=congrArg (PowerSeries.coeff k) (ordinaryLaguerreSeries_diff_shift a z)
  rw [PowerSeries.coeff_derivative,map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_C_mul] at h
  simp only [ordinaryLaguerreSeries_coeff] at h
  rwa [mul_comm] at h

end
end LaguerreDiscriminant
