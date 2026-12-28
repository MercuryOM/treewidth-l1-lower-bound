import Basis
noncomputable section
namespace L5
open scoped Classical
variable {V E U : Type} {k : ℕ} {D : ℝ}

def bit (b : Bool) : ℝ := if b then 1 else 0
def delta (a b : Bool) := |bit a - bit b|

structure Cuts (V : Type) where
  I : Type
  fin : Fintype I
  w : I → ℝ
  nn : ∀ i, 0 ≤ w i
  c : I → V → Bool

namespace Cuts
attribute [instance] fin
def d (C : Cuts V) (x y : V) := ∑ i, C.w i * delta (C.c i x) (C.c i y)

theorem zero (C : Cuts V) (x : V) : C.d x x = 0 := by simp [d,delta]
theorem nnD (C : Cuts V) (x y : V) : 0 ≤ C.d x y :=
  Finset.sum_nonneg fun i _ => mul_nonneg (C.nn i) (abs_nonneg _)
theorem comm (C : Cuts V) (x y : V) : C.d x y = C.d y x :=
  Finset.sum_congr rfl fun _ _ => congrArg _ (abs_sub_comm ..)
theorem tri (C : Cuts V) (x y z : V) : C.d x z ≤ C.d x y + C.d y z := by
  unfold d
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le ..) (C.nn i)

def pull (C : Cuts V) (f : U → V) (s : ℝ) (h : 0 < s) : Cuts U :=
  ⟨C.I,C.fin,fun i => C.w i / s,fun i => div_nonneg (C.nn i) h.le,fun i x => C.c i (f x)⟩
theorem pullD (C : Cuts V) (f : U → V) (s : ℝ) (h : 0 < s) (x y : U) :
    (C.pull f s h).d x y = C.d (f x) (f y) / s := by
  simp only [d,pull,Finset.sum_div,div_mul_eq_mul_div]
  rfl
end Cuts

def Below (X : G V E) (C : Cuts V) :=
  ∀ f, X.Lip f → ∀ x y, |f x-f y| ≤ C.d x y
def Above (X : G V E) (C : Cuts V) (q : ℝ) :=
  ∀ e, C.d (X.a e) (X.b e) ≤ q * X.w e
def Emb (X : G V E) (q : ℝ) := ∃ C, Below X C ∧ Above X C q

def UB (k : ℕ) (D : ℝ) := ∀ (V E : Type) [Finite V] [Finite E] (X : G V E),
  Good X → Width X k → UnitBi X → Emb X D

def Bound (k : ℕ) (D : ℝ) := ∀ q > D, UB k q

theorem Emb.increase {X : G V E} (g : Good X) (a : Emb X D) {q : ℝ} (h : D ≤ q) :
    Emb X q := by
  obtain ⟨C,l,u⟩ := a
  exact ⟨C,l,fun e => (u e).trans (mul_le_mul_of_nonneg_right h (g.pos e).le)⟩

theorem Bound.down {j : ℕ} (u : Bound k D) (h : j ≤ k) : Bound j D := by
  intro q hq V E _ _ X g w
  exact u q hq V E X g (w.mono h)

def line : G Bool Unit := ⟨fun _ => false,fun _ => true,fun _ => 1⟩

theorem UB.one (u : UB k D) (hk : 1 ≤ k) : 1 ≤ D := by
  have g : Good line := by
    refine ⟨fun _ => one_pos,fun _ => Bool.false_ne_true,?_⟩
    intro f h x y
    have a : f false = f true := h ()
    cases x <;> cases y <;> simp [a]
  have w : Width line k := by
    refine ⟨{Finset.univ},.one _ (by simp;omega),fun x => ⟨_,rfl,Finset.mem_univ _⟩,
      fun _ => ⟨_,rfl,Finset.mem_univ _,Finset.mem_univ _⟩⟩
  obtain ⟨C,l,a⟩ := u _ _ _ g w ⟨fun _ => rfl,id,fun _ => Bool.false_ne_true⟩
  have h := (l bit (by intro e;norm_num [line,bit]) _ _).trans (a ())
  norm_num [line,bit] at h
  exact h

theorem Bound.one (u : Bound k D) (hk : 1 ≤ k) : 1 ≤ D := by
  by_contra! h
  obtain ⟨q,a,b⟩ := exists_between h
  exact b.not_ge ((u q a).one hk)

def Worst (k : ℕ) (D : ℝ) := Bound k D ∧ ∀ q, Bound k q → D ≤ q

theorem optimum {r : ℝ} (u : Bound k r) (hk : 1 ≤ k) : ∃ D ≤ r, Worst k D := by
  let S := {q | Bound k q}
  have b : BddBelow S := ⟨1,fun _ h => Bound.one h hk⟩
  refine ⟨sInf S,csInf_le b u,?_,fun q h => csInf_le b h⟩
  intro q h
  obtain ⟨p,hp,lt⟩ := exists_lt_of_csInf_lt (show S.Nonempty from ⟨r,u⟩) h
  exact hp q lt
end L5
