import Main
noncomputable section
namespace M1
open L5 Apex
open scoped Classical
variable {V E C J : Type} {Y : G V E} {c : V → Bool} {q η : ℝ}
  {A : Cuts (Bool ⊕ V)} {n : ℕ}

def spanD (A : Cuts (Bool ⊕ V)) (x y : V) := A.d (.inr x) (.inr y)

theorem S (p : Pick Y c q η A) (col : ∀ e, c (Y.a e) ≠ c (Y.b e))
    (u v : V) (x : ℕ → Bool → V) (z : ℕ → V)
    (first : ∀ b, x 0 b = u) (last : ∀ b, x (n+1) b = v)
    (left : ∀ i ≤ n, ∀ b, ∃ e, Y.a e = x i b ∧ Y.b e = z i)
    (right : ∀ i ≤ n, ∀ b, ∃ e, Y.a e = z i ∧ Y.b e = x (i+1) b) :
    spanD A u v + ∑ i ∈ Finset.range n, spanD A (x (i+1) false) (x (i+1) true)
      ≤ 2*((n:ℝ)+1)*(q+4*η) := by
  let f (i : ℕ) := viewBit A c (x i false) (x i true)
  let d (i : ℕ) := spanD A (x i false) (x i true)
  let h (i : ℕ) := viewBit A c (z i) (z i)
  have step (i : ℕ) (hi : i ≤ n) :
      gap A (f i) (f (i+1)) + (d i + d (i+1))/2 ≤ 2*(q+4*η) := by
    have a := interface p col (x i) (fun _ => z i) (fun b _ => left i hi b)
    have b := interface p col (fun _ => z i) (x (i+1)) (fun _ b => right i hi b)
    rw [Cuts.zero] at a b
    unfold f d spanD
    have t := triangle A (f i) (h i) (f (i+1))
    unfold f h at t
    linarith only [a,b,t]
  have aux (j : ℕ) (hj : j ≤ n) :
      gap A (f 0) (f (j+1)) + (∑ i ∈ Finset.range j, d (i+1)) + d (j+1)/2
        ≤ 2*((j:ℝ)+1)*(q+4*η) := by
    induction j with
    | zero =>
      have a := step 0 hj
      rw [show d 0 = 0 by simp [d,spanD,first,Cuts.zero]] at a
      simpa using a
    | succ j ih =>
      rw [Finset.sum_range_succ]
      push_cast
      linarith only [ih (by omega),step (j+1) hj,triangle A (f 0) (f (j+1)) (f (j+1+1))]
  have a := aux n le_rfl
  simp only [f,d,spanD,first,last,viewBit,same,Cuts.zero,zero_div,add_zero] at a
  exact a

def joint (A : Cuts (Bool ⊕ V)) (x : ℕ → C → V) (n : ℕ) : Cuts C :=
  ⟨Fin n × A.I,inferInstance,fun i => A.w i.2,fun i => A.nn i.2,
    fun i a => A.c i.2 (.inr (x (i.1.val+1) a))⟩

theorem jointD (x : ℕ → C → V) (a b : C) :
    (joint A x n).d a b = ∑ i ∈ Finset.range n, spanD A (x (i+1) a) (x (i+1) b) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [Cuts.d,joint,spanD]
  exact Fintype.sum_prod_type (fun i : Fin n × A.I => A.w i.2 * delta (A.c i.2 (.inr (x (i.1.val+1) a))) (A.c i.2 (.inr (x (i.1.val+1) b))))

theorem transfer {W : G C J} (unit : ∀ e, W.w e = 1)
    (x : ℕ → C → V) {R m : ℝ} (hm : 0 < m) (u v : V)
    (edge : ∀ j, spanD A u v + ∑ i ∈ Finset.range n,
      spanD A (x (i+1) (W.a j)) (x (i+1) (W.b j)) ≤ R)
    (low : ∀ f, W.Lip f → ∀ a b, m * |f a - f b| ≤ (joint A x n).d a b) :
    Emb W ((R-spanD A u v)/m) := by
  refine ⟨(joint A x n).pull id m hm,?_,?_⟩
  · intro f hf a b
    rw [Cuts.pullD,le_div_iff₀ hm,mul_comm]
    exact low f hf a b
  intro j
  rw [Cuts.pullD,unit,mul_one,jointD]
  exact div_le_div_of_nonneg_right (by simp only [id];linarith [edge j]) hm.le
end M1
