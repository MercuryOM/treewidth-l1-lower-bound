import Cuts
noncomputable section
namespace L5
open scoped Classical
variable {V E : Type} {X : G V E} {x y z : V} {r : ℝ}

inductive Walk (X : G V E) (x : V) : V → ℝ → Prop
| nil : Walk X x x 0
| fwd (e : E) {l : ℝ} : Walk X x (X.a e) l → Walk X x (X.b e) (l + X.w e)
| rev (e : E) {l : ℝ} : Walk X x (X.b e) l → Walk X x (X.a e) (l + X.w e)

def shortest (X : G V E) (x y : V) := sInf {l | Walk X x y l}

theorem reach (g : Good X) (a b : V) : Set.Nonempty {l | Walk X a b l} := by
  change ∃ l, Walk X a b l
  let f (x : V) : ℝ := if ∃ l, Walk X a x l then 0 else 1
  have u (e : E) : f (X.a e) = f (X.b e) := by
    have eq : (∃ l, Walk X a (X.a e) l) ↔ ∃ l, Walk X a (X.b e) l :=
      ⟨by rintro ⟨l,h⟩;exact ⟨_,h.fwd e⟩,by rintro ⟨l,h⟩;exact ⟨_,h.rev e⟩⟩
    simp [f,eq]
  have h := g.conn f u b a
  simpa [f,show ∃ l, Walk X a a l from ⟨_,.nil⟩] using h

theorem Walk.nn (p : Walk X x y r) (g : Good X) : 0 ≤ r := by
  induction p with
  | nil => exact le_rfl
  | fwd e _ ih | rev e _ ih => exact add_nonneg ih (g.pos e).le

theorem base (g : Good X) (a b : V) : BddBelow {l | Walk X a b l} :=
  ⟨0,fun _ h => Walk.nn h g⟩
theorem Walk.lower (p : Walk X x y r) (g : Good X) : shortest X x y ≤ r :=
  csInf_le (base g x y) p

theorem shortest_zero (g : Good X) (a : V) : shortest X a a = 0 :=
  le_antisymm (Walk.nil.lower g) (le_csInf (reach g a a) (fun _ h => Walk.nn h g))

theorem distanceLip (g : Good X) (a : V) : X.Lip (shortest X a) := by
  intro e
  rw [abs_le]
  have h : shortest X a (X.b e) - X.w e ≤ shortest X a (X.a e) := by
    apply le_csInf (reach g _ _)
    intro l hl
    exact sub_le_iff_le_add.mpr ((Walk.fwd e hl).lower g)
  have h' : shortest X a (X.a e) - X.w e ≤ shortest X a (X.b e) := by
    apply le_csInf (reach g _ _)
    intro l hl
    exact sub_le_iff_le_add.mpr ((Walk.rev e hl).lower g)
  constructor <;> linarith

theorem lipBound (g : Good X) {f : V → ℝ} (l : X.Lip f) (a b : V) :
    |f a-f b| ≤ shortest X a b := by
  apply le_csInf (reach g a b)
  intro r hr
  change Walk X a b r at hr
  induction hr with
  | nil => simp
  | fwd e _ ih => exact (abs_sub_le ..).trans (add_le_add ih (l e))
  | rev e _ ih =>
    have u := l e
    rw [abs_sub_comm] at u
    exact (abs_sub_le ..).trans (add_le_add ih u)

theorem radius [Finite V] (g : Good X) :
    ∃ B : ℝ, 0 < B ∧ ∀ f, X.Lip f → ∃ a, ∀ x, |a-f x| ≤ B := by
  obtain ⟨r,h⟩ := (Set.finite_range (fun p : V × V => shortest X p.1 p.2)).bddAbove
  refine ⟨max 1 r,lt_of_lt_of_le zero_lt_one (le_max_left ..),?_⟩
  intro f l
  cases isEmpty_or_nonempty V with
  | inl _ => exact ⟨0,fun x => isEmptyElim x⟩
  | inr n =>
    obtain ⟨a⟩ := n
    exact ⟨f a,fun x => (lipBound g l a x).trans
      ((h (Set.mem_range_self (a,x))).trans (le_max_right ..))⟩

theorem metricForm (g : Good X) (C : Cuts V) {q : ℝ} (hq : 0 ≤ q) :
    (Below X C ∧ Above X C q) ↔
    ∀ a b, shortest X a b ≤ C.d a b ∧ C.d a b ≤ q * shortest X a b := by
  constructor
  · rintro ⟨l,h⟩ a b
    constructor
    · have m := l _ (distanceLip g a) a b
      rw [shortest_zero g,zero_sub,abs_neg] at m
      exact (le_abs_self _).trans m
    have u (r : ℝ) (p : Walk X a b r) : C.d a b ≤ q*r := by
      induction p with
      | nil => simp [Cuts.zero]
      | fwd e _ ih =>
        rw [mul_add]
        exact (C.tri ..).trans (add_le_add ih (h e))
      | rev e _ ih =>
        have m := h e
        rw [Cuts.comm] at m
        rw [mul_add]
        exact (C.tri ..).trans (add_le_add ih m)
    rcases hq.eq_or_lt with rfl|pos
    · obtain ⟨r,p⟩ := reach g a b
      simpa using u r p
    rw [mul_comm,← div_le_iff₀ pos]
    exact le_csInf (reach g a b) fun r h' =>
      (div_le_iff₀ pos).mpr (by rw [mul_comm];exact u r h')
  intro h
  refine ⟨fun f l a b => (lipBound g l a b).trans (h a b).1,fun e =>
    (h _ _).2.trans (mul_le_mul_of_nonneg_left ?_ hq)⟩
  simpa using ((Walk.fwd e (Walk.nil (X:=X))).lower g)
end L5
