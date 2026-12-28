import Transfer
noncomputable section
namespace L5
open scoped Classical

variable {V E I J : Type} {k : ℕ} {L D : ℝ}
abbrev s : Bool ⊕ I := Sum.inl false
abbrev t : Bool ⊕ I := Sum.inl true

structure Piece (P : G (Bool ⊕ I) J) (k : ℕ) (L : ℝ) : Prop where
  good : Good P
  width : ∃ T, Tree k T ∧ (∀ x, Has T x) ∧ (∀ j, Pair T (P.a j) (P.b j)) ∧ Pair T s t
  pos : 0 < L
  stem : ∃ j, P.a j = s ∧ P.b j = t ∧ P.w j = L
  potential : ∃ p, P.Lip p ∧ p s = 0 ∧ p t = L

namespace Glue
variable (X : G V E) (P : G (Bool ⊕ I) J)
abbrev Space (V E I : Type) := V ⊕ Σ _ : E, I
def put (e : E) : Bool ⊕ I → Space V E I
| .inl false => .inl (X.a e)
| .inl true => .inl (X.b e)
| .inr i => .inr ⟨e,i⟩

def Z : G (Space V E I) (E × J) :=
  ⟨fun a => put X a.1 (P.a a.2),fun a => put X a.1 (P.b a.2),fun a => P.w a.2⟩

theorem inj (g : Good X) (e : E) : Function.Injective (put (I:=I) X e) := by
  rintro ((_|_)|_) ((_|_)|_) <;> simp [put,g.diff e,(g.diff e).symm]

theorem good (g : Good X) (p : Piece P k L) : Good (Z X P) := by
  refine ⟨fun _ => p.good.pos _,fun j h => p.good.diff j.2 (inj X g j.1 h),?_⟩
  intro f h
  have localEq (e : E) : ∀ x y, f (put X e x) = f (put X e y) :=
    p.good.conn _ (fun j => h (e,j))
  have old := g.conn (fun x => f (.inl x)) (fun e => localEq e s t)
  have rep (x : Space V E I) : ∃ v, f x = f (.inl v) := by
    rcases x with v|⟨e,i⟩
    · exact ⟨v,rfl⟩
    exact ⟨X.a e,localEq e (.inr i) s⟩
  intro x y
  obtain ⟨a,ha⟩ := rep x
  obtain ⟨b,hb⟩ := rep y
  exact ha.trans ((old a b).trans hb.symm)

theorem width [Finite E] (g : Good X) (w : Width X k) (p : Piece P k L) :
    Width (Z X P) k := by
  obtain ⟨T,tT,c,u,⟨b,hb,hs,ht⟩⟩ := p.width
  let F := fun e => liftBag (put (I:=I) X e) ∅ '' T
  have tree (e : E) : Tree k (F e) := tT.lift (inj X g e) (by simp)
  have ports (e : E) : Pair (F e) (.inl (X.a e)) (.inl (X.b e)) :=
    ⟨_,Set.mem_image_of_mem _ hb,memLift hs,memLift ht⟩
  have only (e : E) (x : Space V E I) (h : Has (F e) x) :
      x = .inl (X.a e) ∨ x = .inl (X.b e) ∨ ∃ i : I, x = .inr ⟨e,i⟩ := by
    obtain ⟨y,_,rfl⟩ := (hasLift h).resolve_left (by simp)
    rcases y with (_|_)|i <;> simp [put]
  obtain ⟨B,tr,old,sub⟩ := attach w F tree ports only
  refine ⟨B,tr,?_,?_⟩
  · rintro (x|⟨e,i⟩)
    · exact old x
    obtain ⟨a,ha,hx⟩ := c (.inr i)
    exact ⟨_,sub e (Set.mem_image_of_mem _ ha),memLift hx⟩
  rintro ⟨e,j⟩
  obtain ⟨a,ha,hx,hy⟩ := u j
  exact ⟨_,sub e (Set.mem_image_of_mem _ ha),memLift hx,memLift hy⟩

def fill (f : V → ℝ) (q : E → Bool ⊕ I → ℝ) : Space V E I → ℝ
| .inl x => f x
| .inr ⟨e,i⟩ => q e (.inr i)

theorem paste (f : V → ℝ) (q : E → Bool ⊕ I → ℝ)
    (a : ∀ e, q e s = f (X.a e)) (b : ∀ e, q e t = f (X.b e))
    (l : ∀ e, P.Lip (q e)) :
    (Z X P).Lip (fill f q) ∧ ∀ e x, fill f q (put X e x) = q e x := by
  have eq (e : E) (x : Bool ⊕ I) : fill f q (put X e x) = q e x := by
    rcases x with (_|_)|i
    · exact (a e).symm
    · exact (b e).symm
    rfl
  refine ⟨?_,eq⟩
  rintro ⟨e,j⟩
  simpa only [Z,eq] using (show |fill f q (put X e (P.a j)) - fill f q (put X e (P.b j))| ≤ P.w j
    by rw [eq,eq]; exact l e j)

theorem fit (p : Piece P k L) {x y : ℝ} (h : |x-y| ≤ L) :
    ∃ q, q s = x ∧ q t = y ∧ P.Lip q := by
  obtain ⟨a,l,b,c⟩ := p.potential
  have pos := p.pos
  refine ⟨fun v => x + a v * ((y-x)/L),by simp [b],?_,?_⟩
  · dsimp only; rw [c,mul_div_cancel₀ _ pos.ne'];ring
  intro j
  rw [add_sub_add_left_eq_sub,← sub_mul,abs_mul,abs_div,abs_of_pos pos,abs_sub_comm y]
  exact (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one pos).mpr h)).trans (l j)

variable {X P}
theorem old (p : Piece P k L) (bi : UnitBi X) {C : Cuts (Space V E I)}
    (lo : Below (Z X P) C) : Below X (C.pull Sum.inl L p.pos) := by
  intro f h x y
  let F (z : V) := L*f z
  have b (e : E) : |F (X.a e)-F (X.b e)| ≤ L := by
    unfold F
    rw [← mul_sub,abs_mul,abs_of_pos p.pos]
    exact mul_le_of_le_one_right p.pos.le ((h e).trans_eq (bi.1 e))
  choose q a b' l using fun e => fit P p (b e)
  rw [Cuts.pullD,le_div_iff₀ p.pos,mul_comm,← abs_of_pos p.pos,← abs_mul,mul_sub]
  exact lo _ (paste X P F q a b' l).1 (.inl x) (.inl y)

theorem localCopy (g : Good X) (p : Piece P k L) (e : E) {C : Cuts (Space V E I)}
    (lo : Below (Z X P) C) :
    Below P (C.pull (put X e) 1 one_pos) := by
  intro f h x y
  obtain ⟨j,a,b,c⟩ := p.stem
  have d := h j
  rw [a,b,c] at d
  let F (v : V) := if v = X.b e then f t else f s
  have bd (i : E) : |F (X.a i)-F (X.b i)| ≤ L := by
    unfold F
    split_ifs <;> first | simpa using p.pos.le | exact d | rw [abs_sub_comm];exact d
  choose q u v l using fun i => fit P p (bd i)
  let Q (i : E) := if i = e then f else q i
  have r := paste X P F Q (by
    intro i; by_cases hi : i = e
    · subst i;simp [Q,F,g.diff e]
    simp [Q,hi,u]) (by
    intro i; by_cases hi : i = e
    · subst i;simp [Q,F]
    simp [Q,hi,v]) (by intro i;unfold Q;split;exact h;exact l i)
  have m := lo _ r.1 (put X e x) (put X e y)
  rw [r.2,r.2] at m
  rw [Cuts.pullD,div_one]
  simpa [Q] using m

theorem saturate [Finite I] [Finite J] (p : Piece P k L) (hk : 2 ≤ k) (w : Worst k D)
    {q r : ℝ} (hq : D < q) (hr : r < D) :
    ∃ C, Below P C ∧ Above P C q ∧ r*L < C.d s t := by
  by_contra! bad
  have u : UB k r := by
    intro V E _ _ X g wid bi
    obtain ⟨C,l,h⟩ := w.1.weighted hk (good X P g p) (width X P g wid p) hq
    refine ⟨_,old p bi l,?_⟩
    intro e
    have a : Above P (C.pull (put X e) 1 one_pos) q := by
      intro j
      rw [Cuts.pullD,div_one]
      exact h (e,j)
    have z := bad _ (localCopy g p e l) a
    rw [Cuts.pullD,div_one] at z
    rw [Cuts.pullD,bi.1,mul_one,div_le_iff₀ p.pos]
    exact z
  exact hr.not_ge (w.2 r (fun a ha V E _ _ X g wid bi => (u V E X g wid bi).increase g ha.le))
end Glue
end L5
