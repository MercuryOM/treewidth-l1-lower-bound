import Gain
noncomputable section
namespace L5
open scoped Classical
open Chain

theorem inHead {V : Type} (x : V) (s : Finset V) : x ∈ insert x s := Finset.mem_insert_self ..
theorem inTail {V : Type} {x y : V} {s : Finset V} (h : y ∈ s) : y ∈ insert x s :=
  Finset.mem_insert_of_mem h
theorem fromInsert {V : Type} {x y : V} {s : Finset V} (h : y ∈ insert x s) : y = x ∨ y ∈ s :=
  Finset.mem_insert.mp h

theorem two : Admissible 2 1 := by
  intro V E _ X _ w
  apply assemble X (fun _ => 1) Bool w
  intro e
  let S : Finset (Space (V:=V) (fun _ : E => 1) Bool) := {.inl (X.a e),.inl (X.b e)}
  let z := layer X 1 e 1
  refine ⟨fans S z,fanTree S z (by unfold S;exact
    (Finset.card_insert_le ..).trans (by simp)),⟨S,Or.inl rfl,by simp [S],by simp [S]⟩,?_,?_⟩
  · rintro x ⟨b,h,hx⟩
    rcases h with h|⟨i,rfl⟩
    · have m : b = S := h
      simp [m,S] at hx
      exact hx.imp_right Or.inl
    simp [S] at hx
    rcases hx with rfl|rfl|rfl
    · exact Or.inr (Or.inr ⟨(⟨0,by simp⟩,i),rfl⟩)
    · exact Or.inl rfl
    exact Or.inr (Or.inl rfl)
  intro i hi a b
  change i ≤ 1 at hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · exact ⟨_,Or.inr ⟨b,rfl⟩,inTail (by simp [S]),inHead ..⟩
  exact ⟨_,Or.inr ⟨a,rfl⟩,inHead ..,
    inTail (by change Sum.inl (X.b e) ∈ S;simp [S])⟩

theorem three : Admissible 3 2 := by
  intro V E _ X _ w
  apply assemble X (fun _ => 2) Bool w
  intro e
  let a := layer X 2 e
  let S : Finset (Space (V:=V) (fun _ : E => 2) Bool) := {.inl (X.b e),a 1 false,a 1 true}
  let z : Option Bool → Space (V:=V) (fun _ : E => 2) Bool
    | none => .inl (X.a e)
    | some j => a 2 j
  have sz : S.card ≤ 3 := by
    unfold S
    exact (Finset.card_insert_le ..).trans (Nat.add_le_add_right
      ((Finset.card_insert_le ..).trans (by simp)) 1)
  have mem (b : Bool) : a 1 b ∈ S := by cases b <;> simp [S]
  have endm : Sum.inl (X.b e) ∈ S := by simp [S]
  refine ⟨fans S z,fanTree S z sz,⟨_,Or.inr ⟨none,rfl⟩,inHead ..,
    inTail endm⟩,?_,?_⟩
  · rintro x ⟨b,h,hx⟩
    have aux : x ∈ S ∨ ∃ j, x = z j := by
      rcases h with h|⟨j,rfl⟩
      · exact .inl ((Set.mem_singleton_iff.mp h) ▸ hx)
      rcases fromInsert hx with rfl|m
      · exact .inr ⟨j,rfl⟩
      exact .inl m
    rcases aux with m|⟨(_|j),rfl⟩
    · simp [S] at m
      rcases m with rfl|rfl|rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨(⟨0,by simp⟩,false),rfl⟩)
      exact Or.inr (Or.inr ⟨(⟨0,by simp⟩,true),rfl⟩)
    · exact Or.inl rfl
    exact Or.inr (Or.inr ⟨(⟨1,by simp⟩,j),rfl⟩)
  intro i hi b c
  change i ≤ 2 at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · exact ⟨_,Or.inr ⟨none,rfl⟩,inHead ..,inTail (mem c)⟩
  · exact ⟨_,Or.inr ⟨some c,rfl⟩,inTail (mem b),inHead ..⟩
  exact ⟨_,Or.inr ⟨some b,rfl⟩,inHead ..,inTail endm⟩
end L5
