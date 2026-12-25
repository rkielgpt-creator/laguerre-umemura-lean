module
public import LaguerrePrefactorArithmetic
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section
set_option maxHeartbeats 1000000

theorem vandermonde_append {n:ℕ} (v:Fin n→ℂ) (x:ℂ) :
    (Matrix.vandermonde (Fin.snoc (α:=fun _=>ℂ) v x)).det =
      (Matrix.vandermonde v).det*(∏ i:Fin n,(x-v i)) := by
  classical
  rw [Matrix.det_vandermonde,Matrix.det_vandermonde,Fin.prod_univ_castSucc]
  have hlast : (∏ j > Fin.last n, (Fin.snoc (α:=fun _=>ℂ) v x j-Fin.snoc (α:=fun _=>ℂ) v x (Fin.last n)))=1 := by
    apply Finset.prod_eq_one
    intro j hj
    have h := Finset.mem_Ioi.mp hj
    have h' : n<j.val := h
    omega
  rw [hlast,mul_one]
  have hinner (i:Fin n) : (∏ j > i.castSucc, (Fin.snoc (α:=fun _=>ℂ) v x j-Fin.snoc (α:=fun _=>ℂ) v x i.castSucc)) =
      (∏ j>i, (v j-v i))*(x-v i) := by
    have hf (j:Fin (n+1)) : j∈Finset.Ioi i.castSucc ↔ i.castSucc<j := by simp
    rw [show Finset.Ioi i.castSucc=univ.filter (fun j:Fin (n+1)=>i.castSucc<j) by ext j;simp,
      Finset.prod_filter,Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.castSucc_lt_last,if_true,Fin.castSucc_lt_castSucc_iff]
    rw [←Finset.prod_filter]
    congr 2
    ext j
    simp
  simp_rw [hinner,Finset.prod_mul_distrib]

theorem vandermonde_square_permute {n:ℕ} (v:Fin n→ℂ) (e:Equiv.Perm (Fin n)) :
    (Matrix.vandermonde (fun i=>v (e i))).det^2=(Matrix.vandermonde v).det^2 := by
  have hm : Matrix.vandermonde (fun i=>v (e i))=(Matrix.vandermonde v).submatrix e id := by
    ext i j
    rfl
  rw [hm,Matrix.det_permute,mul_pow]
  have hs : ((Equiv.Perm.sign e:ℤ):ℂ)^2=1 := by
    have h := Int.units_eq_one_or (Equiv.Perm.sign e)
    rcases h with h|h <;> rw [h] <;> norm_num
  rw [hs,one_mul]

def moveLastFun (n t:ℕ) (ht:t≤n) (i:Fin (n+1)) : Fin (n+1) :=
    ⟨if i.val<n then (if i.val<t then i.val else i.val+1) else t,by
      have := i.isLt
      split
      · split <;> omega
      · omega⟩

theorem moveLast_injective (n t:ℕ) (ht:t≤n) : Function.Injective (moveLastFun n t ht) := by
  intro i j he
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  have h := congrArg Fin.val he
  simp only [moveLastFun] at h
  split_ifs at h <;> omega

def moveLastPerm (n t:ℕ) (ht:t≤n) : Equiv.Perm (Fin (n+1)) :=
    Equiv.ofBijective (moveLastFun n t ht) ⟨moveLast_injective n t ht,
      (Finite.injective_iff_surjective).mp (moveLast_injective n t ht)⟩

theorem moveLastPerm_castSucc (n t:ℕ) (ht:t≤n) (i:Fin n) :
    (moveLastPerm n t ht i.castSucc).val=if i.val<t then i.val else i.val+1 := by
  change (moveLastFun n t ht i.castSucc).val=_
  simp [moveLastFun, i.isLt]

theorem moveLastPerm_last (n t:ℕ) (ht:t≤n) :
    (moveLastPerm n t ht (Fin.last n)).val=t := by
  change (moveLastFun n t ht (Fin.last n)).val=_
  simp [moveLastFun]

theorem minimalList_common_append (M n t:ℕ) (hM:t<M) (ht:t≤n) :
    let v : Fin n→ℂ := fun i=>minExponent M t i.val
    (fun i : Fin (n+1) => (minExponent M t i.val:ℂ)) = Fin.snoc (α:=fun _=>ℂ) v (M+n-t:ℕ) ∧
    (fun i : Fin (n+1) => (minExponent M (t+1) (moveLastPerm n t ht i).val:ℂ)) =
      Fin.snoc (α:=fun _=>ℂ) v (t:ℕ) := by
  dsimp
  constructor
  · funext i
    refine Fin.lastCases ?_ (fun k=>?_) i
    · rw [Fin.snoc_last]
      unfold minExponent
      simp [show ¬ n<t by omega]
    · rw [Fin.snoc_castSucc]
      rfl
  · funext i
    refine Fin.lastCases ?_ (fun k=>?_) i
    · rw [Fin.snoc_last,moveLastPerm_last]
      unfold minExponent
      simp
    · rw [Fin.snoc_castSucc,moveLastPerm_castSucc]
      unfold minExponent
      by_cases hk:k.val<t
      · simp [hk,show k.val<t+1 by omega]
      · simp [hk,show ¬k.val+1<t+1 by omega]
        exact_mod_cast (show M+(k.val+1)-(t+1)=M+k.val-t by omega)

end
end LaguerreDiscriminant
