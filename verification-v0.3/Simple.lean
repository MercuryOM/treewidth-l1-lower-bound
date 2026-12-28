import Seed
import RealL1
noncomputable section
namespace L5
open scoped Classical
variable {V E : Type} {X : G V E} {k : ℕ} {D q : ℝ}

def Adj (X : G V E) (x y : V) :=
  ∃ e, (X.a e = x ∧ X.b e = y) ∨ (X.b e = x ∧ X.a e = y)
def Simple (X : G V E) :=
  ∀ e f, (X.a e = X.a f ∧ X.b e = X.b f) ∨ (X.a e = X.b f ∧ X.b e = X.a f) → e = f

theorem thin (g : Good X) (w : Width X k) (bi : UnitBi X) [Finite V] :
    ∃ (J : Type) (_ : Finite J) (Y : G V J), Good Y ∧ Width Y k ∧ Simple Y ∧
      UnitBi Y ∧ ∀ r, Emb Y r → Emb X r := by
  obtain ⟨u,c,h⟩ := bi
  let J := {p : V × V // c p.1 = false ∧ c p.2 = true ∧ Adj X p.1 p.2}
  let Y : G V J := ⟨fun e => e.1.1,fun e => e.1.2,fun _ => 1⟩
  have rep (e : E) : ∃ j, (Y.a j = X.a e ∧ Y.b j = X.b e) ∨
      (Y.a j = X.b e ∧ Y.b j = X.a e) := by
    have ne := h e
    cases a : c (X.a e) <;> cases b : c (X.b e) <;> simp [a,b] at ne
    · exact ⟨⟨(_, _),a,b,e,Or.inl ⟨rfl,rfl⟩⟩,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨⟨(_, _),b,a,e,Or.inr ⟨rfl,rfl⟩⟩,Or.inr ⟨rfl,rfl⟩⟩
  have col (j : J) : c (Y.a j) ≠ c (Y.b j) := by
    rw [show c (Y.a j) = false from j.2.1,show c (Y.b j) = true from j.2.2.1]
    decide
  refine ⟨J,inferInstance,Y,⟨fun _ => one_pos,fun j a => col j (congrArg c a),?_⟩,?_,?_,
    ⟨fun _ => rfl,c,col⟩,?_⟩
  · intro f hf
    apply g.conn f
    intro e
    obtain ⟨j,⟨a,b⟩|⟨a,b⟩⟩ := rep e
    · rw [← a,← b,hf]
    rw [← a,← b,hf]
  · obtain ⟨T,t',v,d⟩ := w
    refine ⟨T,t',v,?_⟩
    intro j
    have r : Adj X (Y.a j) (Y.b j) := j.2.2.2
    obtain ⟨e,⟨a,b⟩|⟨a,b⟩⟩ := r
    · rw [← a,← b];exact d e
    rw [← a,← b]
    obtain ⟨p,z,m,n⟩ := d e
    exact ⟨p,z,n,m⟩
  · rintro i j (⟨a,b⟩|⟨a,b⟩)
    · exact Subtype.ext (Prod.ext a b)
    have p : c (Y.a i) = false := i.2.1
    have m : c (Y.b j) = true := j.2.2.1
    rw [a,m] at p
    contradiction
  rintro r ⟨C,l,a⟩
  refine ⟨C,?_,?_⟩
  · intro f hf
    apply l
    intro j
    have z : Adj X (Y.a j) (Y.b j) := j.2.2.2
    obtain ⟨e,⟨i,b⟩|⟨i,b⟩⟩ := z
    · rw [← i,← b];exact (hf e).trans_eq (u e)
    rw [← i,← b,abs_sub_comm];exact (hf e).trans_eq (u e)
  intro e
  rw [u]
  obtain ⟨j,⟨i,b⟩|⟨i,b⟩⟩ := rep e
  · rw [← i,← b];exact a j
  rw [← i,← b,Cuts.comm];exact a j

inductive Kind
| weighted
| simple
| unit
| bipartite

def Family (a : Kind) (X : G V E) : Prop :=
  match a with
  | .weighted => True
  | .simple => Simple X
  | .unit => Simple X ∧ ∀ e, X.w e = 1
  | .bipartite => Simple X ∧ UnitBi X

theorem member (a : Kind) (h : Simple X) (b : UnitBi X) : Family a X := by
  cases a
  · trivial
  · exact h
  · exact ⟨h,b.1⟩
  exact ⟨h,b⟩

/-- A real upper bound on the supremum of infimal distortions. -/
def Upper (a : Kind) (k : ℕ) (D : ℝ) :=
  ∀ q > D, ∀ (V E : Type) [Finite V] [Finite E] (X : G V E),
    Good X → Width X k → Family a X → RealEmb.{0} X q

universe u
theorem restrict {a : Kind} (hk : 1 ≤ k)
    (H : ∀ (V E : Type) [Finite V] [Finite E] (X : G V E),
      Good X → Width X k → Family a X → RealEmb.{u} X q) : UB k q := by
  have up : UB k (max 0 q) := by
    intro V E _ _ X g w bi
    obtain ⟨J,fi,Y,y,z,i,b,r⟩ := thin g w bi
    apply r
    obtain ⟨Ω,m,μ,f,l⟩ := H _ _ _ y z (member a i b)
    apply fromReal.{u} y _ (le_max_left ..)
    refine ⟨Ω,m,μ,f,fun v v' => ⟨(l v v').1,(l v v').2.trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_right (le_max_right ..)
      (le_csInf (reach y _ _) fun _ p => Walk.nn p y)
  have p := up.one hk
  have h : 0 ≤ q := by
    by_contra! lt
    rw [max_eq_left lt.le] at p
    norm_num at p
  rwa [max_eq_right h] at up

theorem semantics (a : Kind) (hk : 2 ≤ k) : Upper a k D ↔ Bound k D := by
  constructor
  · intro h q hq
    exact restrict (by omega) (h q hq)
  intro h q hq V E _ _ X g w _
  exact toReal g (h.weighted hk g w hq) (by linarith [h.one (by omega)])
end L5
