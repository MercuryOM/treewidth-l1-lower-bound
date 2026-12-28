import Short
noncomputable section
namespace L5.Seed
open scoped Classical
variable (n : ℕ)
abbrev V := Bool ⊕ Fin n
def X : G (V n) (Option (Bool × Fin n)) where
  a
    | none => s
    | some (b,_) => .inl b
  b
    | none => t
    | some (_,i) => .inr i
  w
    | none => 2
    | some _ => 1

theorem valid : Piece (X n) 2 2 := by
  let S : Finset (V n) := {s,t}
  let z : Fin n → V n := Sum.inr
  have a (b : Bool) : Sum.inl b ∈ S := by cases b <;> simp [S,s,t]
  have pair : Pair (fans S z) s t := ⟨_,Or.inl rfl,a _,a _⟩
  let p : V n → ℝ := Sum.elim (fun b => 2 * bit b) (fun _ => 1)
  refine ⟨⟨?_,?_,?_⟩,⟨_,fanTree S z (by simp [S,s,t]),?_,?_,pair⟩,
    by norm_num,⟨none,rfl,rfl,rfl⟩,p,?_,by norm_num [p,s,bit],by norm_num [p,t,bit]⟩
  · rintro (_|⟨b,i⟩) <;> norm_num [X]
  · rintro (_|⟨b,i⟩) <;> simp [X,s,t]
  · intro f h x y
    have aux (u : V n) : f s = f u := by
      rcases u with (_|_)|i
      · rfl
      · exact h none
      exact h (some (false,i))
    exact (aux x).symm.trans (aux y)
  · rintro (b|i)
    · exact ⟨_,Or.inl rfl,a b⟩
    exact ⟨_,Or.inr ⟨i,rfl⟩,inHead ..⟩
  · rintro (_|⟨b,i⟩)
    · exact pair
    exact ⟨_,Or.inr ⟨i,rfl⟩,inTail (a b),inHead ..⟩
  rintro (_|⟨(_|_),i⟩) <;> norm_num [X,p,s,t,bit]

theorem delta_eq (a b : Bool) : delta a b = bit a + bit b - 2*bit a*bit b := by
  cases a <;> cases b <;> norm_num [delta,bit]

theorem seedCut (a b : Bool) (f : Fin n → Bool) :
    (∑ i, ∑ j, delta (f i) (f j)) + n^2/2 * delta a b ≤
    n * ∑ i, (delta a (f i)+delta b (f i)) := by
  by_cases h : a = b
  · subst b
    have u : (∑ i, ∑ j, delta (f i) (f j)) ≤ ∑ i, ∑ j, (delta a (f i) + delta a (f j)) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      unfold delta
      rw [abs_sub_comm (bit a) (bit (f i))]
      exact abs_sub_le .. 
    simp only [show delta a a = 0 by simp [delta],mul_zero,add_zero]
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,← Finset.mul_sum,mul_add] using u
  have one (i) : delta a (f i) + delta b (f i) = 1 := by
    cases a <;> cases b <;> cases f i <;> first | contradiction | norm_num [delta,bit]
  have d : delta a b = 1 := by cases a <;> cases b <;> first | contradiction | norm_num [delta,bit]
  let r := ∑ i, bit (f i)
  have eq : (∑ i, ∑ j, delta (f i) (f j)) = 2*n*r-2*r*r := by
    simp only [delta_eq,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.mul_sum,← Finset.sum_mul]
    unfold r
    ring
  rw [eq,d]
  simp only [one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith [sq_nonneg ((n:ℝ)-2*r)]

theorem summed (C : Cuts (V n)) :
    (∑ i : Fin n, ∑ j : Fin n, C.d (.inr i) (.inr j)) + (n:ℝ)^2/2 * C.d s t ≤
    n * ∑ i : Fin n, (C.d s (.inr i)+C.d t (.inr i)) := by
  have perm (f : Fin n → Fin n → C.I → ℝ) :
      (∑ i, ∑ j, ∑ l, f i j l) = ∑ l, ∑ i, ∑ j, f i j l := by
    simp_rw [show ∀ i, (∑ j, ∑ l, f i j l) = ∑ l, ∑ j, f i j l from fun _ => Finset.sum_comm]
    exact Finset.sum_comm
  unfold Cuts.d
  rw [perm,Finset.mul_sum,← Finset.sum_add_distrib]
  conv_rhs =>
    arg 2
    enter [2,i]
    rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s:=Finset.univ (α:=Fin n)) (t:=Finset.univ (α:=C.I)),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  have m := mul_le_mul_of_nonneg_left (seedCut n (C.c l s) (C.c l t) (fun i => C.c l (.inr i))) (C.nn l)
  simp only [← mul_add,← Finset.mul_sum]
  linarith only [m]

theorem apart {C : Cuts (V n)} (l : Below (X n) C) (i j : Fin n) (h : i ≠ j) :
    2 ≤ C.d (.inr i) (.inr j) := by
  let f : V n → ℝ := Sum.elim (fun _ => 0) (fun k => if k = i then 1 else -1)
  have lip : (X n).Lip f := by
    rintro (_|⟨b,k⟩)
    · norm_num [f,X,s,t]
    by_cases v : k = i <;> norm_num [f,X,v]
  have a := l _ lip (.inr i) (.inr j)
  norm_num [f,h.symm] at a
  exact a

theorem estimate {q r : ℝ} (C : Cuts (V n)) (l : Below (X n) C) (u : Above (X n) C q)
    (sat : r*2 < C.d s t) : 2*n*((n:ℝ)-1) + (n:ℝ)^2*r ≤ 2*n^2*q := by
  have low (i : Fin n) : 2*((n:ℝ)-1) ≤ ∑ j : Fin n, C.d (.inr i) (.inr j) := by
    have h : (∑ j : Fin n, (2 - if i = j then (2:ℝ) else 0)) ≤ ∑ j : Fin n, C.d (.inr i) (.inr j) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases e : i = j
      · simp [e,Cuts.zero]
      simpa [e] using apart n l i j e
    simp [Finset.sum_sub_distrib] at h
    linarith
  have high (i : Fin n) : C.d s (.inr i)+C.d t (.inr i) ≤ 2*q := by
    have h (b : Bool) : C.d (.inl b) (.inr i) ≤ q*1 := u (some (b,i))
    unfold s t
    linarith only [h false,h true]
  have a := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => low i)
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => high i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at a b
  linarith only [summed n C,a,mul_le_mul_of_nonneg_left b (Nat.cast_nonneg (α:=ℝ) n),
    mul_le_mul_of_nonneg_left sat.le (sq_nonneg (n:ℝ))]

theorem lower {D : ℝ} (u : Bound 2 D) : 2 ≤ D := by
  obtain ⟨r,le,w⟩ := optimum u (by decide)
  by_contra! h
  let ε := (2-r)/6
  have he : 0 < ε := by unfold ε;linarith
  obtain ⟨m,hm⟩ := exists_nat_gt (2/(3*ε))
  have ineq := (div_lt_iff₀ (by positivity : 0 < 3*ε)).mp hm
  have pos : 0 < (m:ℝ) := lt_trans (by positivity) hm
  obtain ⟨C,l,a,b⟩ := Glue.saturate (valid m) (by decide) w
    (show r < r+ε by linarith) (show r-ε < r by linarith)
  have eq : r = 2-6*ε := by unfold ε;ring
  linarith only [estimate m C l a b,mul_lt_mul_of_pos_left ineq pos,
    congrArg (fun t : ℝ => (m:ℝ)^2*t) eq]
end L5.Seed
