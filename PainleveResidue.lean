module
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic
@[expose] public section
namespace PainleveV
open HahnSeries
noncomputable section
abbrev LS := LaurentSeries ℂ

def C (c : ℂ) : LS := HahnSeries.single 0 c
def t : LS := HahnSeries.single 1 1
def z (z0 : ℂ) : LS := C z0+t
def deriv (f : LS) : LS := LaurentSeries.derivative ℂ f

def Bound (f : LS) (n : ℤ) : Prop := (n : WithTop ℤ) ≤ f.orderTop
def Lead (f : LS) (n : ℤ) (c : ℂ) : Prop := f.orderTop=n ∧ f.leadingCoeff=c

theorem bound_coeff {f : LS} {n j : ℤ} (h : Bound f n) (hj : j<n) : f.coeff j=0 :=
  coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.mpr hj).trans_le h)

theorem bound_of_coeff {f : LS} {n : ℤ} (h : ∀ j<n, f.coeff j=0) : Bound f n :=
  le_orderTop_iff_forall.mpr fun j hj => h j (WithTop.coe_lt_coe.mp hj)

theorem Bound.mono {f : LS} {n m : ℤ} (h : Bound f n) (hm : m≤n) : Bound f m :=
  (WithTop.coe_le_coe.mpr hm).trans h

theorem Bound.mul {f g : LS} {n m : ℤ} (hf : Bound f n) (hg : Bound g m) :
    Bound (f*g) (n+m) := by
  unfold Bound at *
  rw [orderTop_mul,WithTop.coe_add]
  exact add_le_add hf hg

theorem Bound.add {f g : LS} {n : ℤ} (hf : Bound f n) (hg : Bound g n) :
    Bound (f+g) n := by
  apply bound_of_coeff
  intro j hj
  simp [bound_coeff hf hj,bound_coeff hg hj]

theorem Bound.neg {f : LS} {n : ℤ} (hf : Bound f n) : Bound (-f) n := by
  apply bound_of_coeff
  intro j hj
  simp [bound_coeff hf hj]

theorem Bound.sub {f g : LS} {n : ℤ} (hf : Bound f n) (hg : Bound g n) :
    Bound (f-g) n := by simpa [sub_eq_add_neg] using hf.add hg.neg

theorem Lead.bound {f : LS} {n : ℤ} {c : ℂ} (h : Lead f n c) : Bound f n := by
  unfold Bound; rw [h.1]

theorem Lead.coeff {f : LS} {n : ℤ} {c : ℂ} (h : Lead f n c) : f.coeff n=c := by
  simpa [leadingCoeff,h.1] using h.2

theorem lead_of_coeff {f : LS} {n : ℤ} {c : ℂ} (hb : Bound f n) (hc : f.coeff n=c) (hn : c≠0) :
    Lead f n c := by
  have hne : f.coeff n≠0 := hc ▸ hn
  have he : f.orderTop=n := le_antisymm (orderTop_le_of_coeff_ne_zero hne) hb
  refine ⟨he,?_⟩
  simp [leadingCoeff,he,hc]

theorem Lead.mul {f g : LS} {n m : ℤ} {a b : ℂ} (hf : Lead f n a) (hg : Lead g m b) :
    Lead (f*g) (n+m) (a*b) := by
  constructor
  · rw [orderTop_mul,hf.1,hg.1,WithTop.coe_add]
  · rw [leadingCoeff_mul,hf.2,hg.2]

theorem coeff_deriv (f : LS) (n : ℤ) : (deriv f).coeff n=(n+1:ℤ) • f.coeff (n+1) := by
  simp [deriv,LaurentSeries.derivative,Ring.choose_one_right]

theorem Lead.deriv {f : LS} {n : ℤ} {c : ℂ} (h : Lead f n c) (hn : n≠0) (hc : c≠0) :
    Lead (deriv f) (n-1) ((n:ℂ)*c) := by
  apply lead_of_coeff
  · apply bound_of_coeff
    intro j hj
    rw [coeff_deriv,bound_coeff h.bound (by omega : j+1<n),smul_zero]
  · rw [coeff_deriv,show n-1+1=n by omega,h.coeff,zsmul_eq_mul]
  · exact mul_ne_zero (by exact_mod_cast hn) hc

theorem C_bound (c : ℂ) : Bound (C c) 0 := by
  apply bound_of_coeff
  intro j hj
  simp [C,coeff_single,show j≠(0:ℤ) by omega]

theorem C_lead {c : ℂ} (h : c≠0) : Lead (C c) 0 c :=
  lead_of_coeff (C_bound c) (by simp [C]) h

theorem t_bound : Bound t 1 := by
  apply bound_of_coeff
  intro j hj
  simp [t,coeff_single,show j≠(1:ℤ) by omega]

theorem z_lead {z0 : ℂ} (hz : z0≠0) : Lead (z z0) 0 z0 := by
  apply lead_of_coeff ((C_bound z0).add (t_bound.mono (by omega)))
  · simp [z,C,t,coeff_single]
  · exact hz

/-- Formal Laurent-series version of the Painlevé V sigma equation (2.2),
at the translated nonzero point z₀. -/
def SigmaEq (f : LS) (z0 ν1 ν2 ν3 : ℂ) : Prop :=
  (z z0*deriv (deriv f))^2 =
    (2*(deriv f)^2+(C ν1+C ν2+C ν3-z z0)*deriv f+f)^2 -
      4*deriv f*(deriv f+C ν1)*(deriv f+C ν2)*(deriv f+C ν3)

theorem C_nat (n : ℕ) : C (n:ℂ)=(n:LS) := by
  exact single_zero_natCast n

theorem C_neg (a : ℂ) : C (-a) = -C a := by
  ext i
  simp [C,coeff_single]

/-- The expanded sigma equation: the quartic derivative terms cancel exactly. -/
theorem sigma_expanded {f : LS} {z0 ν1 ν2 ν3 : ℂ} (h : SigmaEq f z0 ν1 ν2 ν3) :
    let a := deriv f
    let b := deriv a
    let Z := z z0
    let S := C ν1+C ν2+C ν3
    let e2 := C ν1*C ν2+C ν1*C ν3+C ν2*C ν3
    let e3 := C ν1*C ν2*C ν3
    (Z*b)*(Z*b) =
      C (-4)*Z*a*a*a+C 4*a*a*f+(S-Z)*(S-Z)*a*a+
      C 2*(S-Z)*a*f+f*f-C 4*e2*a*a-C 4*e3*a := by
  dsimp
  unfold SigmaEq at h
  have h4 : C (4:ℂ)=(4:LS) := C_nat 4
  have h2 : C (2:ℂ)=(2:LS) := C_nat 2
  rw [C_neg,h4,h2]
  change _ = _
  rw [← pow_two (z z0*deriv (deriv f)),h]
  ring

/-- Every pole of a formal Laurent solution at a nonzero point has order one,
and its leading coefficient equals the point itself. -/
theorem residue_rigidity {f : LS} {z0 ν1 ν2 ν3 c : ℂ} {r : ℤ}
    (hz : z0≠0) (hc : c≠0) (hr : r<0) (hl : Lead f r c)
    (heq : SigmaEq f z0 ν1 ν2 ν3) : r = -1 ∧ c=z0 := by
  let a := deriv f
  let b := deriv a
  let Z := z z0
  let S := C ν1+C ν2+C ν3
  let e2 := C ν1*C ν2+C ν1*C ν3+C ν2*C ν3
  let e3 := C ν1*C ν2*C ν3
  have ha : Lead a (r-1) ((r:ℂ)*c) := hl.deriv (by omega) hc
  have ha0 : (r:ℂ)*c≠0 := mul_ne_zero (by exact_mod_cast (show r≠0 by omega)) hc
  have hb : Lead b (r-2) (((r-1:ℤ):ℂ)*((r:ℂ)*c)) := by
    convert ha.deriv (by omega) ha0 using 1 <;> omega
  have hZ : Lead Z 0 z0 := z_lead hz
  have h4 : Lead (C (-4)) 0 (-4) := C_lead (by norm_num)
  have hf := hl.bound
  have hA := ha.bound
  have hB := hb.bound
  have hS : Bound S 0 := ((C_bound ν1).add (C_bound ν2)).add (C_bound ν3)
  have hSZ : Bound (S-Z) 0 := hS.sub hZ.bound
  have hE2 : Bound e2 0 := by
    simpa using (((C_bound ν1).mul (C_bound ν2)).add ((C_bound ν1).mul (C_bound ν3))).add ((C_bound ν2).mul (C_bound ν3))
  have hE3 : Bound e3 0 := by simpa using ((C_bound ν1).mul (C_bound ν2)).mul (C_bound ν3)
  have hdom : Lead (C (-4)*Z*a*a*a) (3*r-3) ((-4)*z0*((r:ℂ)*c)*((r:ℂ)*c)*((r:ℂ)*c)) := by
    convert ((((h4.mul hZ).mul ha).mul ha).mul ha) using 1 <;> ring
  have hL : Bound ((Z*b)*(Z*b)) (2*r-4) := by
    convert (hZ.bound.mul hB).mul (hZ.bound.mul hB) using 1 <;> ring
  have h1 : Bound (C 4*a*a*f) (3*r-2) := by
    convert (((C_bound 4).mul hA).mul hA).mul hf using 1 <;> ring
  have h2 : Bound ((S-Z)*(S-Z)*a*a) (2*r-2) := by
    convert ((hSZ.mul hSZ).mul hA).mul hA using 1 <;> ring
  have h3 : Bound (C 2*(S-Z)*a*f) (2*r-1) := by
    convert (((C_bound 2).mul hSZ).mul hA).mul hf using 1 <;> ring
  have h5 : Bound (f*f) (2*r) := by convert hf.mul hf using 1 <;> ring
  have h6 : Bound (C 4*e2*a*a) (2*r-2) := by
    convert (((C_bound 4).mul hE2).mul hA).mul hA using 1 <;> ring
  have h7 : Bound (C 4*e3*a) (r-1) := by
    convert ((C_bound 4).mul hE3).mul hA using 1 <;> ring
  have he := sigma_expanded heq
  change (Z*b)*(Z*b) = C (-4)*Z*a*a*a+C 4*a*a*f+(S-Z)*(S-Z)*a*a+
      C 2*(S-Z)*a*f+f*f-C 4*e2*a*a-C 4*e3*a at he
  have hcoeff := congrArg (fun g : LS => g.coeff (3*r-3)) he
  simp only [coeff_add,coeff_sub] at hcoeff
  simp only [hdom.coeff,bound_coeff h1 (by omega : 3*r-3<3*r-2),
    bound_coeff h2 (by omega : 3*r-3<2*r-2),bound_coeff h3 (by omega : 3*r-3<2*r-1),
    bound_coeff h5 (by omega : 3*r-3<2*r),bound_coeff h6 (by omega : 3*r-3<2*r-2),
    bound_coeff h7 (by omega : 3*r-3<r-1),add_zero,sub_zero] at hcoeff
  have hr1 : r = -1 := by
    by_contra hn
    rw [bound_coeff hL (by omega : 3*r-3<2*r-4)] at hcoeff
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (-4:ℂ)≠0) hz) ha0) ha0) ha0) hcoeff.symm
  subst r
  have hLc : Lead ((Z*b)*(Z*b)) (-6) ((z0*(2*c))*(z0*(2*c))) := by
    convert (hZ.mul hb).mul (hZ.mul hb) using 1 <;> norm_num <;> ring
  norm_num at hcoeff
  rw [hLc.coeff] at hcoeff
  have he : (4*c^2*z0)*(z0-c)=0 := by linear_combination hcoeff
  exact ⟨rfl,sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hc)) hz)) |>.symm⟩

theorem Lead.ne_zero {f : LS} {n : ℤ} {c : ℂ} (h : Lead f n c) : f≠0 := by
  intro hh
  simp [Lead,hh] at h

theorem Lead.inv {f : LS} {n : ℤ} {c : ℂ} (h : Lead f n c) (hc : c≠0) :
    Lead f⁻¹ (-n) c⁻¹ := by
  have hn := h.ne_zero
  have hi := inv_ne_zero hn
  have hh := congrArg orderTop (mul_inv_cancel₀ hn)
  rw [orderTop_mul,h.1,orderTop_one] at hh
  have hm : f⁻¹.orderTop=((f⁻¹).order:ℤ) := (order_eq_orderTop_of_ne_zero hi).symm
  rw [hm,←WithTop.coe_add] at hh
  have hsum : n+(f⁻¹).order=0 := by exact_mod_cast hh
  have horder : (f⁻¹).order= -n := by omega
  constructor
  · rw [hm,horder]
  · have hh := congrArg leadingCoeff (mul_inv_cancel₀ hn)
    rw [leadingCoeff_mul,h.2,leadingCoeff_one] at hh
    calc
      _ = c⁻¹*(c*(f⁻¹).leadingCoeff) := by field_simp
      _ = c⁻¹ := by rw [hh,mul_one]

theorem Lead.add_bound {f g : LS} {n m : ℤ} {c : ℂ} (h : Lead f n c) (hc : c≠0)
    (hg : Bound g m) (hnm : n<m) : Lead (f+g) n c := by
  apply lead_of_coeff (h.bound.add (hg.mono hnm.le))
  · rw [coeff_add,h.coeff,bound_coeff hg hnm,add_zero]
  · exact hc

/-- At a nonzero root, a logarithmic derivative with the sigma equation has
multiplicity one.  This incorporates an arbitrary regular summand, so it
applies to both the Laguerre and Umemura sigma representations. -/
theorem logarithmic_root_simple {p reg : LS} {z0 ν1 ν2 ν3 c : ℂ} {q : ℤ}
    (hz : z0≠0) (hc : c≠0) (hq : 0<q) (hp : Lead p q c)
    (hregular : Bound reg 0)
    (hsigma : SigmaEq (z z0*deriv p/p+reg) z0 ν1 ν2 ν3) :
    q=1 := by
  have hqc : (q:ℂ)≠0 := by exact_mod_cast (show q≠0 by omega)
  have hd := hp.deriv (by omega) hc
  have hlead : Lead (z z0*deriv p/p) (-1) (z0*(q:ℂ)) := by
    have h := ((z_lead hz).mul hd).mul (hp.inv hc)
    rw [div_eq_mul_inv]
    convert h using 1
    · omega
    · field_simp
  have hlead' := hlead.add_bound (mul_ne_zero hz hqc) hregular (by omega)
  obtain ⟨_,he⟩ := residue_rigidity hz (mul_ne_zero hz hqc) (by omega) hlead' hsigma
  have heq : (q:ℂ)=1 := mul_left_cancel₀ hz (by simpa using he)
  exact_mod_cast heq

end
end PainleveV
