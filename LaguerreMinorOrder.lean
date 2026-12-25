module
public import LaguerreDeformation
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

theorem positiveFactor_eval_zero (D j : ℕ) :
    (positiveFactor D j).eval 0=((D-j).factorial:ℂ) := by
  unfold positiveFactor
  rw [eval_comp,eval_add,eval_X,eval_one,zero_add]
  exact ascPochhammer_eval_one ℂ (D-j)

theorem positiveFactor_nonroot (D j : ℕ) : ¬(positiveFactor D j).IsRoot 0 := by
  unfold Polynomial.IsRoot
  rw [positiveFactor_eval_zero]
  exact_mod_cast Nat.factorial_ne_zero (D-j)

theorem negativeFactor_split {j q : ℕ} (h : q<j) :
    negativeFactor j q=(ascPochhammer ℂ (j-q-1)).comp (X+Polynomial.C (-((j-q-1:ℕ):ℂ))) * X := by
  apply Polynomial.funext
  intro δ
  unfold negativeFactor
  simp only [eval_comp,eval_add,eval_X,eval_C,eval_mul]
  have hh : j-q=(j-q-1)+1 := by omega
  rw [hh,ascPochhammer_succ_eval]
  rw [show δ+((q:ℂ)-j+1)=δ+ -((j-q-1:ℕ):ℂ) by push_cast [Nat.cast_sub (by omega : q≤j),Nat.cast_sub (by omega : 1≤j-q)];ring]
  rw [show δ+ -((j-q-1:ℕ):ℂ)+(j-q-1:ℕ)=δ by ring]
  simp

theorem negativeFactor_regular_nonroot (k : ℕ) :
    ¬((ascPochhammer ℂ k).comp (X+Polynomial.C (-(k:ℂ)))).IsRoot 0 := by
  unfold Polynomial.IsRoot
  rw [eval_comp,eval_add,eval_X,eval_C,zero_add,ascPochhammer_eval_eq_zero_iff]
  rintro ⟨r,hr,he⟩
  rw [neg_neg] at he
  have hh : r=k := by exact_mod_cast he
  omega

theorem negativeFactor_ne_zero (j q : ℕ) : negativeFactor j q≠0 := by
  by_cases h : q<j
  · rw [negativeFactor_split h]
    apply mul_ne_zero
    · exact fun he => negativeFactor_regular_nonroot (j-q-1) (by change Polynomial.eval 0 _=0; rw [he,Polynomial.eval_zero])
    · exact X_ne_zero
  · simp [negativeFactor,Nat.sub_eq_zero_of_le (by omega : j≤q),ascPochhammer_zero]

theorem negativeFactor_multiplicity (j q : ℕ) :
    (negativeFactor j q).rootMultiplicity 0=if q<j then 1 else 0 := by
  by_cases h : q<j
  · rw [if_pos h,negativeFactor_split h]
    have hn : (ascPochhammer ℂ (j-q-1)).comp (X+Polynomial.C (-((j-q-1:ℕ):ℂ)))≠0 :=
      fun he => negativeFactor_regular_nonroot (j-q-1) (by change Polynomial.eval 0 _=0; rw [he,Polynomial.eval_zero])
    rw [rootMultiplicity_mul (mul_ne_zero hn X_ne_zero),rootMultiplicity_eq_zero (negativeFactor_regular_nonroot _)]
    rw [zero_add]
    simpa using (Polynomial.rootMultiplicity_X_sub_C_self (x:=(0:ℂ)))
  · simp [negativeFactor,Nat.sub_eq_zero_of_le (by omega : j≤q),h,ascPochhammer_zero]

theorem entryScalar_choose (D q : ℕ) :
    entryScalar D q = (D.factorial:ℂ)⁻¹*(D.choose q:ℂ)*(-1:ℂ)^q := by
  unfold entryScalar
  by_cases h : q≤D
  · rw [if_pos h]
    have h1 : (D.choose q:ℂ)*(q.factorial:ℂ)*((D-q).factorial:ℂ)=(D.factorial:ℂ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
    have ha : (D.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero D
    have hb : (q.factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero q
    have hc : ((D-q).factorial:ℂ)≠0 := by exact_mod_cast Nat.factorial_ne_zero (D-q)
    field_simp
    rw [←h1]
    ring
  · rw [if_neg h,Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem entryScalar_det_ne_zero (m n : ℕ) (q : Fin n→ℕ) (hq : StrictMono q)
    (hmax : ∀ k, q k≤m+n) :
    (Matrix.of fun i k : Fin n=>entryScalar (m+i.val+1) (q k)).det≠0 := by
  have he : (Matrix.of fun i k : Fin n=>entryScalar (m+i.val+1) (q k)) =
      diagonal (fun i : Fin n => ((m+i.val+1).factorial:ℂ)⁻¹)*pascalMinor m n q*
      diagonal (fun k : Fin n => (-1:ℂ)^(q k)) := by
    apply Matrix.ext
    intro i k
    simp [Matrix.mul_diagonal,Matrix.diagonal_mul,pascalMinor,entryScalar_choose]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,Matrix.det_diagonal]
  have hL : (∏ i:Fin n,((m+i.val+1).factorial:ℂ)⁻¹)≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact inv_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (m+i.val+1))
  have hR : (∏ i:Fin n,(-1:ℂ)^(q i))≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact pow_ne_zero _ (by norm_num)
  exact mul_ne_zero (mul_ne_zero hL (pascalMinor_nonzero m n q hq hmax)) hR

theorem rootMultiplicity_finset_prod {ι : Type*} (s : Finset ι) (f : ι→ℂ[X])
    (hn : ∀ i∈s,f i≠0) :
    (∏ i∈s,f i).rootMultiplicity 0=∑ i∈s,(f i).rootMultiplicity 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa := hn a (mem_insert_self _ _)
    have hfs : ∀ i∈s,f i≠0 := fun i hi => hn i (mem_insert_of_mem hi)
    rw [prod_insert ha,sum_insert ha,rootMultiplicity_mul (mul_ne_zero hfa (prod_ne_zero_iff.mpr hfs)),ih hfs]

/-- The exact delta-order of the coefficient minor in equations (3.8)
to (3.11). This is the gamma-free polynomial identity, with actual
nonzero determinant factors, including parameters at which the original
gamma expressions are singular. -/
theorem coefficient_minor_order (m n j : ℕ) (hj : j≤m+1) (q : Fin n→ℕ)
    (hq : StrictMono q) (hmax : ∀ k,q k≤m+n) :
    let M : Matrix (Fin n) (Fin n) ℂ[X] := Matrix.of fun i k =>
      deformationCoefficient (m+i.val+1) j (q k)
    M.det≠0 ∧ M.det.rootMultiplicity 0=∑ k:Fin n,if q k<j then 1 else 0 := by
  dsimp
  let M : Matrix (Fin n) (Fin n) ℂ[X] := Matrix.of fun i k => deformationCoefficient (m+i.val+1) j (q k)
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i k => entryScalar (m+i.val+1) (q k)
  let B := Polynomial.C.mapMatrix A
  let L : Fin n→ℂ[X] := fun i => positiveFactor (m+i.val+1) j
  let R : Fin n→ℂ[X] := fun k => negativeFactor j (q k)
  let W : Fin n→ℂ[X] := fun k => positiveFactor (q k) j
  have hM : M*diagonal W=diagonal L*B*diagonal R := by
    apply Matrix.ext
    intro i k
    simp only [M,L,R,W,B,A,RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.of_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
    rw [coefficient_factorization _ _ _ (by omega : j≤m+i.val+1)]
    ring
  have hd := congrArg Matrix.det hM
  simp only [Matrix.det_mul,Matrix.det_diagonal] at hd
  have hB : B.det=Polynomial.C A.det := by rw [RingHom.map_det]
  rw [hB] at hd
  have hA : A.det≠0 := entryScalar_det_ne_zero m n q hq hmax
  have hC : Polynomial.C A.det ≠0 := by simp [hA]
  have hLn : ∀ i:Fin n, L i≠0 := fun i he => positiveFactor_nonroot (m+i.val+1) j (by simpa [L,he,Polynomial.IsRoot])
  have hWn : ∀ i:Fin n, W i≠0 := fun i he => positiveFactor_nonroot (q i) j (by simpa [W,he,Polynomial.IsRoot])
  have hRn : ∀ i:Fin n, R i≠0 := fun i => negativeFactor_ne_zero j (q i)
  have hLP : (∏ i,L i)≠0 := prod_ne_zero_iff.mpr fun i _ => hLn i
  have hRP : (∏ i,R i)≠0 := prod_ne_zero_iff.mpr fun i _ => hRn i
  have hWP : (∏ i,W i)≠0 := prod_ne_zero_iff.mpr fun i _ => hWn i
  have hMn : M.det≠0 := by
    intro h
    rw [h,zero_mul] at hd
    exact (mul_ne_zero (mul_ne_zero hLP hC) hRP) hd.symm
  have hmult := congrArg (rootMultiplicity 0) hd
  rw [rootMultiplicity_mul (mul_ne_zero hMn hWP),
      rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hLP hC) hRP),
      rootMultiplicity_mul (mul_ne_zero hLP hC),rootMultiplicity_C,
      rootMultiplicity_finset_prod _ _ (fun i _=>hLn i),
      rootMultiplicity_finset_prod _ _ (fun i _=>hWn i),
      rootMultiplicity_finset_prod _ _ (fun i _=>hRn i)] at hmult
  have hL0 : ∀ i:Fin n,(L i).rootMultiplicity 0=0 :=
    fun i => rootMultiplicity_eq_zero (positiveFactor_nonroot _ _)
  have hW0 : ∀ i:Fin n,(W i).rootMultiplicity 0=0 :=
    fun i => rootMultiplicity_eq_zero (positiveFactor_nonroot _ _)
  have hR1 : ∀ i:Fin n,(R i).rootMultiplicity 0=if q i<j then 1 else 0 :=
    fun i => negativeFactor_multiplicity j (q i)
  simp only [hL0,hW0,hR1,Finset.sum_const_zero,add_zero,zero_add] at hmult
  exact ⟨hMn,hmult⟩

end
end LaguerreDiscriminant
