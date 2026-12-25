module
public import LaguerreEulerWronskian
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

def oddPrefix {n:ℕ} (p:Fin n→ℂ[X]) : (r:ℕ)→ℕ→Fin (n+r)→ℂ[X]
  | 0, _ => p
  | r+1,a => Fin.cons (X^(2*a+1)) (oddPrefix p r (a+1))

def oddPrefixWeight (n d:ℕ) : (r:ℕ)→ℕ→Fin (n+r)→ℂ
  | 0,_ => fun _=>1
  | r+1,a => Fin.cons ((2*(a:ℂ)+1)-d) (oddPrefixWeight n d r (a+1))

theorem oddPrefixWeight_ne {n d r a:ℕ} (hd:d<2*a+1) :
    ∀ i:Fin (n+r),oddPrefixWeight n d r a i≠0 := by
  induction r generalizing a with
  | zero => simp [oddPrefixWeight]
  | succ r ih =>
    intro i
    cases i using Fin.cases with
    | zero =>
      simp only [oddPrefixWeight,Fin.cons_zero]
      have hn : ((2*a+1:ℕ):ℂ)≠(d:ℂ) := by exact_mod_cast (Nat.ne_of_gt hd)
      push_cast at hn
      exact sub_ne_zero.mpr hn
    | succ i =>
      simp only [oddPrefixWeight,Fin.cons_succ]
      exact ih (by omega) i

theorem shiftEuler_oddPrefix {n:ℕ} (p:Fin n→ℂ[X]) (d r a:ℕ) :
    (fun i=>shiftEuler d (oddPrefix p r a i))=
      fun i=>Polynomial.C (oddPrefixWeight n d r a i)*oddPrefix (fun j=>shiftEuler d (p j)) r a i := by
  induction r generalizing a with
  | zero => funext i; simp [oddPrefix,oddPrefixWeight]
  | succ r ih =>
    funext i
    cases i using Fin.cases with
    | zero =>
      simp only [oddPrefix,oddPrefixWeight,Fin.cons_zero,shiftEuler_other]
      push_cast
      rfl
    | succ i =>
      simp only [oddPrefix,oddPrefixWeight,Fin.cons_succ]
      exact congrFun (ih (a+1)) i

def oddTransform : ℕ→ℕ→ℂ[X]→ℂ[X]
  | 0,_,p => p
  | r+1,a,p => oddTransform r (a+1) (shiftEuler (2*a+1) p)

theorem oddTransform_C_mul (r a:ℕ) (c:ℂ) (p:ℂ[X]) :
    oddTransform r a (Polynomial.C c*p)=Polynomial.C c*oddTransform r a p := by
  induction r generalizing a p with
  | zero => rfl
  | succ r ih => rw [oddTransform,shiftEuler_C_mul,ih,oddTransform]

def prefixRowExponent (n r:ℕ) : ℕ := ∑ i∈range r,(n+i)
def prefixOddExponent (a r:ℕ) : ℕ := ∑ i∈range r,(2*(a+i)+1)

theorem prefixRowExponent_succ (n r:ℕ) :
    prefixRowExponent n (r+1)=prefixRowExponent n r+(n+r) := by
  unfold prefixRowExponent
  rw [Finset.sum_range_succ]

theorem prefixOddExponent_succ (a r:ℕ) :
    prefixOddExponent a (r+1)=prefixOddExponent (a+1) r+(2*a+1) := by
  unfold prefixOddExponent
  rw [Finset.sum_range_succ']
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  omega

theorem oddPrefix_eliminate {n:ℕ} (p:Fin n→ℂ[X]) (r a:ℕ) :
    ∃ c:ℂ,c≠0 ∧
      X^(prefixRowExponent n r)*(wronskianMatrix (oddPrefix p r a)).det =
      Polynomial.C c*X^(prefixOddExponent a r)*
        (wronskianMatrix fun j=>oddTransform r a (p j)).det := by
  classical
  induction r generalizing a p with
  | zero => exact ⟨1,one_ne_zero,by simp [prefixRowExponent,prefixOddExponent,oddPrefix,oddTransform]⟩
  | succ r ih =>
    let D:=2*a+1
    let f:Fin n→ℂ[X] := fun j=>shiftEuler D (p j)
    let w:=∏ i:Fin (n+r),oddPrefixWeight n D r (a+1) i
    have hw:w≠0 := Finset.prod_ne_zero_iff.mpr
      (fun i _=>oddPrefixWeight_ne (by dsimp [D];omega) i)
    have hshift : (wronskianMatrix fun j=>shiftEuler D (oddPrefix p r (a+1) j)).det =
        Polynomial.C w*(wronskianMatrix (oddPrefix f r (a+1))).det := by
      rw [shiftEuler_oddPrefix,wronskian_C_mul]
    have hpre := wronskian_prepend_monomial D (oddPrefix p r (a+1))
    change X^(n+r)*(wronskianMatrix (oddPrefix p (r+1) a)).det =
      X^D*(wronskianMatrix fun j=>shiftEuler D (oddPrefix p r (a+1) j)).det at hpre
    rw [hshift] at hpre
    obtain ⟨c,hc,hc'⟩ := ih f (a+1)
    refine ⟨w*c,mul_ne_zero hw hc,?_⟩
    rw [prefixRowExponent_succ,prefixOddExponent_succ]
    simp only [pow_add]
    calc
      _ = X^(prefixRowExponent n r)*(X^(n+r)*(wronskianMatrix (oddPrefix p (r+1) a)).det) := by ring
      _ = _ := by
        rw [hpre]
        have hmain : X^(prefixRowExponent n r)*(X^D*(Polynomial.C w*(wronskianMatrix (oddPrefix f r (a+1))).det)) =
            X^D*Polynomial.C w*(X^(prefixRowExponent n r)*(wronskianMatrix (oddPrefix f r (a+1))).det) := by ring
        rw [hmain,hc',Polynomial.C_mul]
        simp only [oddTransform]
        unfold f D
        ring

end
end LaguerreDiscriminant
