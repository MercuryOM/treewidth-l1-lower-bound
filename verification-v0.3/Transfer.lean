import Width
noncomputable section
namespace L5
open scoped Classical
variable {V E : Type} [Finite V] [Finite E] {X : G V E} {k : ℕ} {D : ℝ}

/- Simultaneously round each scaled length up to a positive even integer. -/
omit [Finite V] in
theorem roundUp (g : Good X) {q : ℝ} (d : 0 < D) (dq : D < q) :
    ∃ (s : ℝ) (n : E → ℕ), 0 < s ∧ (∀ e, n e % 2 = 1) ∧
      (∀ e, s*X.w e ≤ (n e+1:ℝ)) ∧ (∀ e, (n e+1:ℝ)*D ≤ q*X.w e*s) := by
  obtain ⟨r,hr⟩ := (Set.finite_range (fun e => 2*D/((q-D)*X.w e))).bddAbove
  let s := max r 1
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  let m (e : E) := ⌈s*X.w e/2⌉₊
  have ll (e : E) : s*X.w e/2 ≤ (m e:ℝ) := Nat.le_ceil _
  have p (e : E) : 0 < m e := by
    have a := lt_of_lt_of_le (half_pos (mul_pos hs (g.pos e))) (ll e)
    exact_mod_cast a
  have eq (e : E) : ((2*m e - 1 : ℕ):ℝ)+1 = 2*(m e:ℝ) := by
    have := p e
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  refine ⟨s,fun e => 2*m e-1,hs,fun e => by have := p e; change (2*m e-1)%2 = 1; omega,?_,?_⟩
  · intro e
    rw [eq];linarith [ll e]
  intro e
  rw [eq]
  have h : 2*D / ((q-D)*X.w e) ≤ s :=
    (hr (Set.mem_range_self e)).trans (le_max_left ..)
  have b := (div_le_iff₀ (mul_pos (sub_pos.mpr dq) (g.pos e))).mp h
  have t : (m e:ℝ) < s*X.w e/2 + 1 :=
    Nat.ceil_lt_add_one (half_pos (mul_pos hs (g.pos e))).le
  linarith [mul_lt_mul_of_pos_right t d]

open Chain in
theorem Bound.weighted (u : Bound k D) (hk : 2 ≤ k) (g : Good X) (w : Width X k)
    {q : ℝ} (h : D < q) : Emb X q := by
  obtain ⟨r,a,b⟩ := exists_between h
  have d := u.one (by omega)
  obtain ⟨s,n,hs,even,ll,uu⟩ := roundUp g (by linarith : 0 < r) b
  obtain ⟨gy,bi⟩ := valid X n Unit g (fun _ => false) (by simp [even])
  have wy := assemble X n Unit w (fun e => ⟨_,long X n Unit e g (k:=k) (by simpa using hk)⟩)
  obtain ⟨A,l,t⟩ := u r a _ _ _ gy wy bi
  refine ⟨_,oldLower X n Unit l hs ll,?_⟩
  intro e
  rw [Cuts.pullD,div_le_iff₀ hs]
  exact (oldUpper X n Unit A e () r t).trans (uu e)
end L5
