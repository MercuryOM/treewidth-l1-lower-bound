import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
noncomputable section
namespace L5
open MeasureTheory
open scoped Classical

structure G (V E : Type) where
  a : E → V
  b : E → V
  w : E → ℝ

variable {V E U J : Type} {k : ℕ}
def G.Lip (X : G V E) (f : V → ℝ) :=
  ∀ e, |f (X.a e) - f (X.b e)| ≤ X.w e

def G.Joined (X : G V E) :=
  ∀ f : V → ℝ, (∀ e, f (X.a e) = f (X.b e)) → ∀ x y, f x = f y

structure Good (X : G V E) : Prop where
  pos : ∀ e, 0 < X.w e
  diff : ∀ e, X.a e ≠ X.b e
  conn : X.Joined

def UnitBi (X : G V E) :=
  (∀ e, X.w e = 1) ∧ ∃ c : V → Bool, ∀ e, c (X.a e) ≠ c (X.b e)

abbrev Bags (V : Type) := Set (Finset V)
def Has (T : Bags V) (x : V) := ∃ b ∈ T, x ∈ b
def Pair (T : Bags V) (x y : V) := ∃ b ∈ T, x ∈ b ∧ y ∈ b

/-- Binary assembly of bag trees. At a join add a tree edge between
the two designated bags, which must contain the entire overlap. -/
inductive Tree (k : ℕ) : Bags V → Prop
| one (b : Finset V) (size : b.card ≤ k+1) : Tree k {b}
| join {A B : Bags V} (l : Tree k A) (r : Tree k B)
    {a b : Finset V} (ha : a ∈ A) (hb : b ∈ B)
    (run : ∀ x, Has A x → Has B x → x ∈ a ∧ x ∈ b) : Tree k (A ∪ B)

def Width (X : G V E) (k : ℕ) :=
  ∃ T : Bags V, Tree k T ∧ (∀ x, Has T x) ∧ ∀ e, Pair T (X.a e) (X.b e)

theorem Tree.mono {T : Bags V} (h : Tree k T) {j : ℕ} (u : k ≤ j) : Tree j T := by
  induction h with
  | one b s => exact .one _ (by omega)
  | join _ _ a b h l r => exact .join l r a b h

theorem Width.mono {X : G V E} (w : Width X k) {j : ℕ} (h : k ≤ j) : Width X j := by
  obtain ⟨T,t,c,d⟩ := w
  exact ⟨T,t.mono h,c,d⟩

def liftBag (i : V → U) (s : Finset U) (b : Finset V) := b.image i ∪ s

theorem hasLift {T : Bags V} {i : V → U} {s : Finset U} {y : U} :
    Has (liftBag i s '' T) y → y ∈ s ∨ ∃ x, Has T x ∧ i x = y := by
  rintro ⟨_,⟨b,h,rfl⟩,hy⟩
  rcases Finset.mem_union.mp hy with l|r
  · obtain ⟨x,u,e⟩ := Finset.mem_image.mp l
    exact .inr ⟨x,⟨b,h,u⟩,e⟩
  exact .inl r

theorem memLift {i : V → U} {s : Finset U} {b : Finset V} {x : V} (h : x ∈ b) :
    i x ∈ liftBag i s b := Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)

theorem Tree.lift {T : Bags V} (t : Tree k T) {i : V → U} (hi : Function.Injective i)
    {s : Finset U} {j : ℕ} (sz : k+s.card ≤ j) : Tree j (liftBag i s '' T) := by
  induction t with
  | one b h =>
    rw [Set.image_singleton]
    apply Tree.one
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add_right Finset.card_image_le _).trans (by omega))
  | @join A B _ _ a b ha hb run l r =>
    rw [Set.image_union]
    apply Tree.join l r (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb)
    intro y hy hz
    by_cases h : y ∈ s
    · exact ⟨Finset.mem_union_right _ h,Finset.mem_union_right _ h⟩
    obtain ⟨x,hx,rfl⟩ := (hasLift hy).resolve_left h
    obtain ⟨z,hz',e⟩ := (hasLift hz).resolve_left h
    cases hi e
    exact ⟨memLift (run _ hx hz').1,memLift (run _ hx hz').2⟩

theorem Tree.someBag {T : Bags V} (t : Tree k T) : ∃ b, b ∈ T := by
  cases t with
  | one b _ => exact ⟨b,rfl⟩
  | join _ _ ha _ _ => exact ⟨_,Or.inl ha⟩

/-- Attach finitely many subtrees. Private vertices lie in disjoint fibres. -/
theorem attach [Finite E] {X : G V E} (w : Width X k) {I : E → Type}
    (F : E → Bags (V ⊕ (Σ e, I e))) (t : ∀ e, Tree k (F e))
    (ports : ∀ e, Pair (F e) (.inl (X.a e)) (.inl (X.b e)))
    (only : ∀ e x, Has (F e) x → x = .inl (X.a e) ∨ x = .inl (X.b e) ∨
      ∃ i : I e, x = .inr ⟨e,i⟩) :
    ∃ T, Tree k T ∧ (∀ x : V, Has T (.inl x)) ∧ ∀ e, F e ⊆ T := by
  obtain ⟨A,h,c,d⟩ := w
  let B := liftBag (Sum.inl : V → V ⊕ (Σ e, I e)) ∅ '' A
  let R (s : Finset E) := B ∪ {b | ∃ e ∈ s, b ∈ F e}
  have step (s : Finset E) : Tree k (R s) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa [R,B] using (h.lift (i:=Sum.inl) (s:=(∅ : Finset (V ⊕ (Σ e, I e))))
        Sum.inl_injective (j:=k) (by simp))
    | @insert e s he ih =>
      have eq : R (insert e s) = R s ∪ F e := by
        ext b
        simp [R,or_left_comm,or_comm]
      rw [eq]
      obtain ⟨a,ha,u,v⟩ := d e
      obtain ⟨b,hb,i,j⟩ := ports e
      apply Tree.join ih (t e) (a:=liftBag Sum.inl ∅ a) (Or.inl (Set.mem_image_of_mem _ ha)) hb
      intro x hx hy
      rcases only e x hy with rfl|rfl|⟨z,rfl⟩
      · exact ⟨memLift u,i⟩
      · exact ⟨memLift v,j⟩
      obtain ⟨b',hb',hz⟩ := hx
      rcases hb' with ha'|⟨f,hf,hb'⟩
      · rcases hasLift (T:=A) (i:=Sum.inl) (s:=∅) ⟨b',ha',hz⟩ with h0|⟨_,_,h0⟩ <;> simp at h0
      rcases only f _ ⟨b',hb',hz⟩ with h0|h0|⟨_,h0⟩
      · contradiction
      · contradiction
      have ee : e = f := congrArg Sigma.fst (Sum.inr.inj h0)
      exact (he (ee.symm ▸ hf)).elim
  let :=  Fintype.ofFinite E
  refine ⟨_,step Finset.univ,?_,fun e b hb => Or.inr ⟨e,Finset.mem_univ _,hb⟩⟩
  intro x
  obtain ⟨b,hb,hx⟩ := c x
  exact ⟨_,Or.inl (Set.mem_image_of_mem _ hb),memLift hx⟩
end L5

