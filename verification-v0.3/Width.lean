import Chain
noncomputable section
namespace L5
open scoped Classical
variable {V E : Type} {k : ℕ}

def fans {I : Type} (s : Finset V) (z : I → V) : Bags V :=
  {s} ∪ Set.range (fun i => insert (z i) s)

theorem fanTree {I : Type} [Finite I] (s : Finset V) (z : I → V) (sz : s.card ≤ k) :
    Tree k (fans s z) := by
  let := Fintype.ofFinite I
  have aux (t : Finset I) : Tree k ({s} ∪ {b | ∃ i ∈ t, b = insert (z i) s} : Bags V) := by
    induction t using Finset.induction_on with
    | empty => simpa using (Tree.one (k:=k) s (by omega))
    | @insert i t hi ih =>
      let b := insert (z i) s
      have eq : ({s} ∪ {b | ∃ j ∈ insert i t, b = insert (z j) s} : Bags V) =
          ({s} ∪ {b | ∃ j ∈ t, b = insert (z j) s}) ∪ {b} := by
        ext a
        simp [b,or_left_comm]
      rw [eq]
      by_cases h : Has ({s} ∪ {b | ∃ j ∈ t, b = insert (z j) s}) (z i)
      · obtain ⟨a,ha,hu⟩ := h
        have sub : s ⊆ a := by
          rcases ha with (ha|⟨j,_,rfl⟩)
          · exact (Set.mem_singleton_iff.mp ha) ▸ Finset.Subset.refl _
          exact Finset.subset_insert ..
        apply Tree.join ih (Tree.one b ((Finset.card_insert_le ..).trans (by omega))) ha rfl
        rintro x _ ⟨c,hc,hx⟩
        have hb : x ∈ b := (Set.mem_singleton_iff.mp hc) ▸ hx
        refine ⟨?_,hb⟩
        rcases Finset.mem_insert.mp hb with rfl|h'
        · exact hu
        exact sub h'
      apply Tree.join ih (Tree.one b ((Finset.card_insert_le ..).trans (by omega)))
        (a:=s) (Or.inl rfl) rfl
      rintro x hx ⟨c,hc,hx'⟩
      have hb : x ∈ b := (Set.mem_singleton_iff.mp hc) ▸ hx'
      exact ⟨(Finset.mem_insert.mp hb).resolve_left (fun e => h (e ▸ hx)),hb⟩
  simpa [fans,Set.range,eq_comm] using aux Finset.univ

namespace Chain
variable (X : G V E) (n : E → ℕ) (C : Type) [Fintype C] [Nonempty C] (e : E)
def row (i : ℕ) := Finset.univ.image (atL X n C e i)
def block (i : ℕ) := insert (Sum.inl (X.a e)) (row X n C e i ∪ row X n C e (i+1))
def run (i : ℕ) : Bags (Space (V:=V) n C) := {b | ∃ j ≤ i, b = block X n C e j}
omit [Nonempty C] in
theorem inRow (i : ℕ) (c : C) : atL X n C e i c ∈ row X n C e i :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

omit [Nonempty C] [Fintype C] in
theorem layer_unique (g : Good X) (i j : ℕ) (hi : i ≤ n e+1) (hj : j ≤ n e+1)
    (a b : C) (h : atL X n C e i a = atL X n C e j b) : i = j := by
  cases i <;> cases j <;> simp only [atL,pt] at h
  · rfl
  all_goals split_ifs at h <;> simp [g.diff e,(g.diff e).symm] at h
  all_goals omega

omit [Nonempty C] in
theorem runTree (g : Good X) (sz : 2*Fintype.card C ≤ k) (i : ℕ) (hi : i ≤ n e) :
    Tree k (run X n C e i) := by
  have one (j : ℕ) : Tree k {block X n C e j} := by
    apply Tree.one
    apply (Finset.card_insert_le ..).trans
    apply Nat.add_le_add_right
    apply (Finset.card_union_le ..).trans
    have h (l : ℕ) : (row X n C e l).card ≤ Fintype.card C :=
      Finset.card_image_le.trans (by simp)
    have := h j
    have := h (j+1)
    omega
  induction i with
  | zero =>
    have eq : run X n C e 0 = {block X n C e 0} := by ext; simp [run]
    rw [eq];exact one _
  | succ i ih =>
    have eq : run X n C e (i+1) = run X n C e i ∪ {block X n C e (i+1)} := by
      ext b
      simp only [run,Set.mem_ofPred_eq,Set.mem_union,Set.mem_singleton_iff]
      constructor
      · rintro ⟨j,h,rfl⟩
        rcases Nat.lt_or_eq_of_le h with h|rfl
        · exact .inl ⟨j,by omega,rfl⟩
        exact .inr rfl
      rintro (⟨j,h,rfl⟩|rfl)
      · exact ⟨j,by omega,rfl⟩
      exact ⟨_,le_rfl,rfl⟩
    rw [eq]
    apply Tree.join (ih (by omega)) (one _) (a:=block X n C e i) ⟨_,le_rfl,rfl⟩ rfl
    rintro x ⟨_,⟨j,hj,rfl⟩,hx⟩ ⟨b,hb,hx'⟩
    have hh : x ∈ block X n C e (i+1) := (Set.mem_singleton_iff.mp hb) ▸ hx'
    refine ⟨?_,hh⟩
    simp only [block,Finset.mem_insert,Finset.mem_union] at hx hh ⊢
    rcases hh with u|u|u
    · exact Or.inl u
    · exact Or.inr (Or.inr u)
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp u
    rcases hx with hx|hx|hx
    · exact Or.inl hx
    all_goals
      obtain ⟨d,_,h⟩ := Finset.mem_image.mp hx
      have := layer_unique X n C e g _ _ (by omega) (by omega) _ _ h
      omega

def Local (F : Bags (Space (V:=V) n C)) (k : ℕ) :=
  Tree k F ∧ Pair F (.inl (X.a e)) (.inl (X.b e)) ∧
  (∀ x, Has F x → x = .inl (X.a e) ∨ x = .inl (X.b e) ∨
    ∃ i : Fin (n e) × C, x = .inr ⟨e,i⟩) ∧
  ∀ i ≤ n e, ∀ a b, Pair F (atL X n C e i a) (atL X n C e (i+1) b)

theorem long (g : Good X) (sz : 2*Fintype.card C ≤ k) :
    Local X n C e (run X n C e (n e)) k := by
  refine ⟨runTree X n C e g sz _ le_rfl,⟨_,⟨_,le_rfl,rfl⟩,Finset.mem_insert_self ..,
    Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)⟩,?_,?_⟩
  · simpa using inRow X n C e (n e+1) (Classical.arbitrary C)
  · rintro x ⟨_,⟨j,_,rfl⟩,hx⟩
    simp only [block,Finset.mem_insert,Finset.mem_union] at hx
    rcases hx with h|h|h
    · exact Or.inl h
    all_goals
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp h
      simp only [atL,pt]
      split <;> simp
    split <;> simp; omega
  · intro i hi a b
    exact ⟨_,⟨i,hi,rfl⟩,Finset.mem_insert_of_mem (Finset.mem_union_left _ (inRow ..)),
      Finset.mem_insert_of_mem (Finset.mem_union_right _ (inRow ..))⟩

omit [Fintype C] [Nonempty C] in
theorem assemble [Finite E] (w : Width X k)
    (h : ∀ f, ∃ F, Local X n C f F k) : Width (Y X n C) k := by
  choose F hf using h
  obtain ⟨T,t,old,sub⟩ := attach w F (fun i => (hf i).1) (fun i => (hf i).2.1)
    (fun i => (hf i).2.2.1)
  have edge (f : E) (i : ℕ) (hi : i ≤ n f) (a b : C) :
      Pair T (atL X n C f i a) (atL X n C f (i+1) b) := by
    obtain ⟨B,u,v⟩ := (hf f).2.2.2 i hi a b
    exact ⟨B,sub f u,v⟩
  refine ⟨T,t,?_,fun j => edge j.1 _ (Nat.le_of_lt_succ j.2.1.isLt) _ _⟩
  rintro (x|⟨f,i,a⟩)
  · exact old x
  obtain ⟨b,hb,_,u⟩ := edge f i.val i.isLt.le a a
  exact ⟨b,hb,by rw [inner] at u;exact u⟩
end Chain
end L5
