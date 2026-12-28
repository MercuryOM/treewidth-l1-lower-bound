import Iterate
noncomputable section
namespace Exclusion
open L5
open scoped Classical
variable {V E : Type} {k r : ℕ} {X : G V E}
-- Standard disjoint nonempty connected branch sets, with an edge between each pair.
structure Model (X : G V E) (r : ℕ) where
  branch : Fin r → Set V
  nonempty : ∀ i, (branch i).Nonempty
  separate : ∀ i j x, x ∈ branch i → x ∈ branch j → i = j
  connected : ∀ i (P : V → Prop),
    (∀ x y, x ∈ branch i → y ∈ branch i → Adj X x y → (P x ↔ P y)) →
      ∀ x y, x ∈ branch i → y ∈ branch i → (P x ↔ P y)
  touch : ∀ i j, i ≠ j → ∃ x ∈ branch i, ∃ y ∈ branch j, Adj X x y

def U (r : ℕ) : EReal :=
  sSup {d | ∃ (V E : Type) (_ : Finite V) (_ : Finite E) (X : G V E),
    Good X ∧ IsEmpty (Model X r) ∧ d = distortion X}

variable {A B : Bags V} {a b : Finset V} {S : Fin r → Set V}
def Seen (A : Bags V) (s : Set V) := ∃ x ∈ s, Has A x
def Meets (a : Finset V) (s : Set V) := ∃ x ∈ s, x ∈ a
def Together (A : Bags V) (S : Fin r → Set V) :=
  ∀ i j, ∃ c ∈ A, Meets c (S i) ∧ Meets c (S j)
def Coherent (A : Bags V) (s : Set V) :=
  ∀ P : V → Prop, (∀ x y, x ∈ s → y ∈ s → Pair A x y → (P x ↔ P y)) →
    ∀ x y, x ∈ s → y ∈ s → Has A x → Has A y → (P x ↔ P y)
def Cross (A B : Bags V) (a b : Finset V) :=
  ∀ x, Has A x → Has B x → x ∈ a ∧ x ∈ b

theorem joint {s : Set V} (c : Coherent (A ∪ B) s) (t : Cross A B a b)
    (l : Seen A s) (u : Seen B s) : Meets a s := by
  obtain ⟨x,hx,d,h,m⟩ := l
  obtain ⟨y,hy,e,j,n⟩ := u
  by_contra fail
  have no (v) (hv : v ∈ s) (g : Has B v) : ¬Has A v :=
    fun h => fail ⟨v,hv,(t v h g).1⟩
  have same : ∀ z w, z ∈ s → w ∈ s → Pair (A ∪ B) z w → (Has A z ↔ Has A w) := by
    rintro z w hz hw ⟨k,hk|hk,p,q⟩
    · exact iff_of_true ⟨k,hk,p⟩ ⟨k,hk,q⟩
    exact iff_of_false (no z hz ⟨k,hk,p⟩) (no w hw ⟨k,hk,q⟩)
  exact no y hy ⟨e,j,n⟩ ((c _ same x y hx hy ⟨d,.inl h,m⟩ ⟨e,.inr j,n⟩).mp ⟨d,h,m⟩)

theorem restrict {s : Set V} (c : Coherent (A ∪ B) s) (t : Cross A B a b)
    (ha : a ∈ A) : Coherent A s := by
  intro P const x y hx hy gx gy
  let Q (z : V) := if Has A z then P z else ∃ w ∈ s, w ∈ a ∧ P w
  have same (z) (hz : z ∈ s) (gz : Has B z) : Q z ↔ ∃ w ∈ s, w ∈ a ∧ P w := by
    unfold Q;split
    · rename_i h
      have m := (t z h gz).1
      exact ⟨fun u => ⟨z,hz,m,u⟩,by
        rintro ⟨w,hw,mw,pw⟩
        exact (const _ _ hz hw ⟨a,ha,m,mw⟩).mpr pw⟩
    rfl
  have agree : ∀ z w, z ∈ s → w ∈ s → Pair (A ∪ B) z w → (Q z ↔ Q w) := by
    rintro z w hz hw ⟨k,hk|hk,p,q⟩
    · have l : Has A z := ⟨k,hk,p⟩
      have u : Has A w := ⟨k,hk,q⟩
      simpa [Q,l,u] using const z w hz hw ⟨k,hk,p,q⟩
    exact (same z hz ⟨k,hk,p⟩).trans (same w hw ⟨k,hk,q⟩).symm
  have lift (v) : Has A v → Has (A ∪ B) v := by
    rintro ⟨d,h,m⟩;exact ⟨d,.inl h,m⟩
  simpa [Q,gx,gy] using c Q agree x y hx hy (lift _ gx) (lift _ gy)

theorem side (c : ∀ i, Coherent (A ∪ B) (S i)) (t : Cross A B a b) (ha : a ∈ A)
    (u : Together (A ∪ B) S) (v : ∀ i, Seen A (S i)) : Together A S := by
  intro i j
  obtain ⟨d,h|h,p,q⟩ := u i j
  · exact ⟨d,h,p,q⟩
  have m (l) (g : Meets d (S l)) : Meets a (S l) := by
    obtain ⟨x,hx,e⟩ := g
    exact joint (c l) t (v l) ⟨x,hx,d,h,e⟩
  exact ⟨a,ha,m i p,m j q⟩

theorem helly (tree : Tree k A) (c : ∀ i, Coherent A (S i)) (u : Together A S) :
    ∃ d ∈ A, d.card ≤ k+1 ∧ ∀ i, Meets d (S i) := by
  induction tree with
  | one d h =>
    refine ⟨d,rfl,h,fun i => ?_⟩
    obtain ⟨e,rfl,p,_⟩ := u i i
    exact p
  | @join A B _ _ a b ha hb t l r =>
    by_cases h : ∀ i, Seen A (S i)
    · obtain ⟨d,m,z⟩ := l (fun i => restrict (c i) t ha) (side c t ha u h)
      exact ⟨d,.inl m,z⟩
    push Not at h
    obtain ⟨i,hi⟩ := h
    have v (j) : Seen B (S j) := by
      obtain ⟨d,h|h,⟨x,hx,m⟩,⟨y,hy,n⟩⟩ := u i j
      · exact (hi ⟨x,hx,d,h,m⟩).elim
      exact ⟨y,hy,d,h,n⟩
    have rev : Cross B A b a := fun x z w => (t x w z).symm
    rw [Set.union_comm] at c u
    obtain ⟨d,m,z⟩ := r (fun j => restrict (c j) rev hb) (side c rev hb u v)
    exact ⟨d,.inr m,z⟩


theorem order (w : Width X k) (m : Model X r) : r ≤ k+1 := by
  obtain ⟨T,t,v,e⟩ := w
  have cover (x y) (a : Adj X x y) : Pair T x y := by
    rcases a with ⟨j,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact e j
    obtain ⟨d,g,h,u⟩ := e j
    exact ⟨d,g,u,h⟩
  have c (i) : Coherent T (m.branch i) := by
    intro P h x y a b _ _
    exact m.connected i P (fun z u g l h' => h z u g l (cover z u h')) x y a b
  have u : Together T m.branch := by
    intro i j
    by_cases a : i = j
    · subst j
      obtain ⟨x,h⟩ := m.nonempty i
      obtain ⟨d,b,l⟩ := v x
      exact ⟨d,b,⟨x,h,l⟩,⟨x,h,l⟩⟩
    obtain ⟨x,h,y,g,p⟩ := m.touch i j a
    obtain ⟨d,b,l,q⟩ := cover x y p
    exact ⟨d,b,⟨x,h,l⟩,⟨y,g,q⟩⟩
  obtain ⟨d,_,b,h⟩ := helly t c u
  unfold Meets at h
  choose x hx l using h
  let F : Fin r → ↥d := fun i => ⟨x i,l i⟩
  have inj : Function.Injective F := by
    intro i j h
    have a : x i = x j := congrArg Subtype.val h
    exact m.separate i j _ (hx i) (a.symm ▸ hx j)
  have card := Fintype.card_le_of_injective F inj
  simpa using (show r ≤ k+1 from (show r ≤ d.card by simpa using card).trans b)

theorem excluded (w : Width X k) (h : k+1 < r) : IsEmpty (Model X r) :=
  ⟨fun m => h.not_ge (order w m)⟩

theorem transfer (a : Kind) (h : k+1 < r) : T a k ≤ U r := by
  apply sSup_le
  rintro _ ⟨V,E,f,g,Y,y,w,_,rfl⟩
  exact le_sSup ⟨V,E,f,g,Y,y,excluded w h,rfl⟩
end Exclusion
