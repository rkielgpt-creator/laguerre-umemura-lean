module
public import LaguerreMasudaForwardAugment
@[expose] public section
namespace LaguerreDiscriminant
open Polynomial Matrix Finset
noncomputable section

/-- The differential contiguity formula holds for signed indices as well. -/
theorem signedLaguerre_diff_contiguity (a z : ℂ) (k : ℤ) :
    ((k+1:ℤ):ℂ)*(signedLaguerre (k+1) a).eval z =
      (a+1)*(signedLaguerre k (a+1)).eval z-z*(signedLaguerre k (a+2)).eval z := by
  by_cases hk : 0≤k
  · lift k to ℕ using hk
    rw [show ((k:ℤ)+1)=((k+1:ℕ):ℤ) by omega,signedLaguerre_nat,signedLaguerre_nat,signedLaguerre_nat]
    push_cast
    exact laguerre_diff_contiguity a z k
  · rw [signedLaguerre_neg (k:=k) (a+1) (by omega),signedLaguerre_neg (k:=k) (a+2) (by omega)]
    by_cases he : k+1=0
    · simp [he]
    · rw [signedLaguerre_neg (k:=k+1) a (by omega)]
      simp

/-- The top-row transformation used in (B.7), valid even at negative degrees
and for every complex parameter without any division. -/
theorem masudaB7_top_row (t x : ℂ) (d : ℤ) :
    x*(signedLaguerre (d-1) (t+1)).eval (-x)+
      t*(signedLaguerre d t).eval (-x) =
      ((d:ℂ)+t)*(signedLaguerre d (t-1)).eval (-x) := by
  have h := signedLaguerre_diff_contiguity (t-1) (-x) (d-1)
  rw [show d-1+1=d by omega,show t-1+1=t by ring,show t-1+2=t+1 by ring] at h
  have hp := signedLaguerre_pascal_eval d (t-1) (-x)
  rw [show t-1+1=t by ring] at hp
  linear_combination -h-t*hp

/-- The bottom-row transformation used in (B.7). -/
theorem masudaB7_bottom_row (t x : ℂ) (e : ℤ) :
    t*(signedLaguerre e t).eval x-x*(signedLaguerre e (t+1)).eval x =
      ((e+1:ℤ):ℂ)*(signedLaguerre (e+1) (t-1)).eval x := by
  have h:=signedLaguerre_diff_contiguity (t-1) x e
  rw [show t-1+1=t by ring,show t-1+2=t+1 by ring] at h
  exact h.symm

def masudaB7Weights (m n : ℕ) (a : ℂ) (i : Fin (m+n+1)) : ℂ :=
  if i.val<m then (2*i.val+1:ℕ)+a-(m+n:ℕ)
  else (((n:ℤ)-m-2*(i.val-m:ℕ)+(m+n:ℕ)+1:ℤ):ℂ)

def masudaB7Mix (k : ℕ) (a z : ℂ) : Matrix (Fin (k+1)) (Fin (k+1)) ℂ :=
  Matrix.of fun i j=>(if i=j then (if j.val=0 then 1 else z/2) else 0)+
    (if i.val+1=j.val then a-k+i.val else 0)

theorem masudaB7Mix_det (k : ℕ) (a z : ℂ) : (masudaB7Mix k a z).det=(z/2)^k := by
  have ht : (masudaB7Mix k a z).IsUpperTriangular := by
    intro i j h
    have hh : j.val < i.val := h
    have hn : i.val+1≠j.val := by omega
    have hne : i≠j := by intro e; subst j; exact (lt_irrefl _) hh
    simp [masudaB7Mix,hne,hn]
  rw [Matrix.det_of_isUpperTriangular ht,Fin.prod_univ_succ]
  simp [masudaB7Mix,div_pow]

theorem masudaB7Mix_apply {k : ℕ} (M : Matrix (Fin (k+1)) (Fin (k+1)) ℂ)
    (a z : ℂ) (i j : Fin (k+1)) :
    (M*masudaB7Mix k a z) i j =
      if h : 0<j.val then
        M i j*(z/2)+M i ⟨j.val-1,by omega⟩*(a-k+(j.val-1:ℕ))
      else M i j := by
  classical
  rw [Matrix.mul_apply]
  simp only [masudaB7Mix,Matrix.of_apply,mul_add,Finset.sum_add_distrib]
  have hd : (∑ x:Fin (k+1),M i x*(if x=j then (if j.val=0 then 1 else z/2) else 0)) =
      M i j*(if j.val=0 then 1 else z/2) := by simp
  rw [hd]
  by_cases h : 0<j.val
  · rw [dif_pos h,if_neg (by omega)]
    let l : Fin (k+1):=⟨j.val-1,by omega⟩
    have hh : l.val+1=j.val := by dsimp [l]; omega
    rw [Finset.sum_eq_single l]
    · simp [l,hh]; ring
    · intro b hb hn
      have hb' : b.val+1≠j.val := by
        intro hb'
        apply hn
        apply Fin.ext
        dsimp [l]
        omega
      simp [hb']
    · simp
  · rw [dif_neg h,if_pos (by omega : j.val=0)]
    have hh : ∀ b : Fin (k+1),b.val+1≠j.val := by intro b; omega
    simp [hh]

def masudaB7Matrix (m n : ℕ) (a z : ℂ) :
    Matrix (Fin (m+n+1)) (Fin (m+n+1)) ℂ :=
  Matrix.of fun i j=>if j.val=0 then masudaAugmentedForward m n a z i j / masudaB7Weights m n a i
    else if i.val<m then
      (signedLaguerre ((2*i.val+2:ℕ)-(j.val:ℕ):ℤ) (a-(m+n-j.val:ℕ)-2)).eval (-z/2)
    else (-1:ℂ)^(m+n-j.val+1)*
      (signedLaguerre ((n:ℤ)-m-2*(i.val-m:ℕ)+(m+n:ℕ)+1) (a-(m+n-j.val:ℕ)-2)).eval (z/2)

theorem masudaB7_matrix (m n : ℕ) (a z : ℂ)
    (hW : ∀ i,masudaB7Weights m n a i≠0) :
    masudaAugmentedForward m n a z*masudaB7Mix (m+n) a z =
      diagonal (masudaB7Weights m n a)*masudaB7Matrix m n a z := by
  apply Matrix.ext
  intro i j
  rw [masudaB7Mix_apply,Matrix.diagonal_mul]
  simp only [masudaB7Matrix,Matrix.of_apply]
  by_cases hj : j.val=0
  · rw [if_pos hj,dif_neg (by omega)]
    field_simp [hW i]
  · have hj' : 0<j.val := by omega
    rw [if_neg hj,dif_pos hj']
    have hle : j.val≤m+n := Nat.le_of_lt_succ j.isLt
    have hp : m+n-(j.val-1)=m+n-j.val+1 := by omega
    let t : ℂ:=a-(m+n-j.val:ℕ)-1
    have hta : a-(m+n:ℕ)+(j.val-1:ℕ)=t := by
      dsimp [t]
      push_cast [Nat.cast_sub hle,Nat.cast_sub (by omega : 1≤j.val)]
      ring
    rw [hta]
    by_cases hi : i.val<m
    · simp only [masudaAugmentedForward,masudaB7Weights,Matrix.of_apply,if_pos hi]
      rw [hp]
      have ht1 : a-(m+n-j.val:ℕ)=t+1 := by dsimp [t]; ring
      have ht0 : a-((m+n-j.val+1:ℕ):ℂ)=t := by dsimp [t]; push_cast; ring
      have ht2 : a-(m+n-j.val:ℕ)-2=t-1 := by dsimp [t]; ring
      rw [ht1,ht0,show t+1-2=t-1 by ring]
      let d : ℤ:=((2*i.val+2:ℕ):ℤ)-j.val
      have hd1 : ((2*i.val+1:ℕ):ℤ)-j.val=d-1 := by dsimp [d]; omega
      have hd0 : ((2*i.val+1:ℕ):ℤ)-(j.val-1:ℕ)=d := by dsimp [d]; omega
      rw [hd1,hd0]
      change _ = _ * (signedLaguerre d (t-1)).eval _
      have hh : (2*i.val+1:ℕ)+a-(m+n:ℕ)=(d:ℂ)+t := by
        dsimp [t,d]
        push_cast [Nat.cast_sub hle]
        ring
      rw [hh]
      have he:=masudaB7_top_row t (z/2) d
      rw [neg_div]
      linear_combination he
    · simp only [masudaAugmentedForward,masudaB7Weights,Matrix.of_apply,if_neg hi]
      rw [hp]
      have ht1 : a-(m+n-j.val:ℕ)=t+1 := by dsimp [t]; ring
      have ht0 : a-((m+n-j.val+1:ℕ):ℂ)=t := by dsimp [t]; push_cast; ring
      have ht2 : a-(m+n-j.val:ℕ)-2=t-1 := by dsimp [t]; ring
      rw [ht1,ht0,show t+1-2=t-1 by ring]
      let e : ℤ:=(n:ℤ)-m-2*(i.val-m:ℕ)+(m+n:ℕ)
      change (-1:ℂ)^(m+n-j.val)*(signedLaguerre e (t+1)).eval (z/2)*(z/2)+
        (-1:ℂ)^(m+n-j.val+1)*(signedLaguerre e t).eval (z/2)*t =
        (((e+1:ℤ):ℂ))*((-1:ℂ)^(m+n-j.val+1)*(signedLaguerre (e+1) (t-1)).eval (z/2))
      have hh:=masudaB7_bottom_row t (z/2) e
      simp only [pow_succ]
      linear_combination -((-1:ℂ)^(m+n-j.val))*hh

theorem masudaB7_det (m n : ℕ) (a z : ℂ) (hW : ∀ i,masudaB7Weights m n a i≠0) :
    (masudaMatrix m n a z).det*(z/2)^(m+n) =
      (∏ i,masudaB7Weights m n a i)*(masudaB7Matrix m n a z).det := by
  have h:=congrArg Matrix.det (masudaB7_matrix m n a z hW)
  rw [Matrix.det_mul,Matrix.det_mul,masudaAugmentedForward_det,masudaB7Mix_det,Matrix.det_diagonal] at h
  exact h

end
end LaguerreDiscriminant
