import Patch
noncomputable section
namespace M1
open L5 Chain
open scoped Classical
variable {V E C J H : Type} {k : ℕ}

def leaf (b : Finset V) (h : H) : Finset (V ⊕ H) :=
  insert (.inr h) (liftBag Sum.inl ∅ b)

theorem leafMem {b : Finset V} {h : H} {x : V ⊕ H} :
    x ∈ leaf b h ↔ x = .inr h ∨ ∃ v ∈ b, Sum.inl v = x := by
  unfold leaf
  rw [Finset.mem_insert]
  simp [liftBag]

theorem leaves [Finite H] {T : Bags V} (t : Tree k T) (all : ∀ x, Has T x)
    (N : H → Finset V) (sz : ∀ h, (N h).card ≤ k)
    (cov : ∀ h, ∃ b ∈ T, N h ⊆ b) :
    ∃ R : Bags (V ⊕ H), Tree k R ∧ (∀ x, Has R x) ∧ ∀ h, leaf (N h) h ∈ R := by
  let B := liftBag (Sum.inl : V → V ⊕ H) ∅ '' T
  let R (s : Finset H) := B ∪ {b | ∃ h ∈ s, b = leaf (N h) h}
  have a (s : Finset H) : Tree k (R s) := by
    induction s using Finset.induction_on with
    | empty =>
      simpa [R,B] using t.lift (s:=(∅ : Finset (V ⊕ H))) (i:=Sum.inl) Sum.inl_injective (j:=k) (by simp)
    | @insert h s nh ih =>
      have eq : R (insert h s) = R s ∪ {leaf (N h) h} := by
        ext b;simp [R,or_left_comm]
      have l : Tree k {leaf (N h) h} := by
        apply Tree.one
        unfold leaf
        apply (Finset.card_insert_le ..).trans
        have size {U : Type} (i : V → U) (s : Finset V) : (liftBag i ∅ s).card ≤ s.card := by
          simp only [liftBag,Finset.union_empty]
          exact Finset.card_image_le
        exact Nat.add_le_add_right ((size _ _).trans (sz h)) _
      obtain ⟨b,hb,sub⟩ := cov h
      rw [eq]
      apply Tree.join ih l (a:=liftBag Sum.inl ∅ b) (Or.inl (Set.mem_image_of_mem _ hb)) rfl
      rintro x ⟨d,hd,m⟩ ⟨u,hu,v⟩
      have p : x ∈ leaf (N h) h := (Set.mem_singleton_iff.mp hu) ▸ v
      refine ⟨?_,p⟩
      rcases leafMem.mp p with rfl|⟨y,hy,rfl⟩
      · rcases hd with hd|⟨j,hj,rfl⟩
        · rcases hasLift (T:=T) (i:=Sum.inl) (s:=∅) ⟨_,hd,m⟩ with u|⟨_,_,u⟩ <;> simp at u
        have eq' : h = j := by simpa using leafMem.mp m
        exact (nh (eq'.symm ▸ hj)).elim
      exact memLift (sub hy)
  let := Fintype.ofFinite H
  have incl (h : H) : leaf (N h) h ∈ R Finset.univ := Or.inr ⟨h,Finset.mem_univ _,rfl⟩
  refine ⟨_,a Finset.univ,?_,incl⟩
  rintro (x|h)
  · obtain ⟨b,hb,u⟩ := all x
    exact ⟨_,Or.inl (Set.mem_image_of_mem _ hb),memLift u⟩
  exact ⟨_,incl h,leafMem.mpr (.inl rfl)⟩

theorem width [Finite E] [Finite J] [Fintype C] [Nonempty C] (X : G V E) (W : G C J)
    (n : ℕ) (g : Good X) (w : Width X k) (sz : 2*Fintype.card C ≤ k) :
    Width (net X W n) k := by
  let m : E → ℕ := fun _ => n
  have L (e : E) := long X m C e g sz
  obtain ⟨T,t,old,sub⟩ := attach w (fun e => run X m C e n) (fun e => (L e).1)
    (fun e => (L e).2.1) (fun e => (L e).2.2.1)
  have all (x : Base V E C n) : Has T x := by
    rcases x with v|⟨e,i,b⟩
    · exact old v
    obtain ⟨d,hd,_,p⟩ := (L e).2.2.2 i.val i.isLt.le b b
    rw [inner] at p
    exact ⟨_,sub e hd,p⟩
  let N (h : Hub E C J n) := row X m C h.1 h.2.1.val ∪ row X m C h.1 (h.2.1.val+1)
  have card (h) : (N h).card ≤ k := by
    have r (e i) : (row X m C e i).card ≤ Fintype.card C := Finset.card_image_le.trans (by simp)
    apply (Finset.card_union_le ..).trans
    exact (Nat.add_le_add (r _ _) (r _ _)).trans (by omega)
  have cov (h) : ∃ b ∈ T, N h ⊆ b := by
    refine ⟨block X m C h.1 h.2.1.val,sub h.1 ⟨_,Nat.le_of_lt_succ h.2.1.isLt,rfl⟩,?_⟩
    intro x hx;unfold block;exact Finset.mem_insert_of_mem hx
  obtain ⟨R,r,a,b⟩ := leaves t all N card cov
  refine ⟨R,r,a,?_⟩
  rintro ⟨h,(_|_),u⟩
  · exact ⟨_,b h,leafMem.mpr (.inr ⟨_,Finset.mem_union_left _ (inRow X m C _ _ _),rfl⟩),
      leafMem.mpr (.inl rfl)⟩
  exact ⟨_,b h,leafMem.mpr (.inl rfl),leafMem.mpr (.inr ⟨_,Finset.mem_union_right _ (inRow X m C _ _ _),rfl⟩)⟩
end M1
