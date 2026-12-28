import Cuts
noncomputable section
namespace L5
open scoped Classical
namespace Chain
variable {V E : Type} (X : G V E) (n : E → ℕ) (C : Type)
abbrev Space := V ⊕ Σ e : E, Fin (n e) × C
abbrev Index := Σ e : E, Fin (n e+1) × C × C

def pt (e : E) (i : ℕ) (c : C) : Space (V:=V) n C :=
  if h : i < n e then .inr ⟨e,⟨i,h⟩,c⟩ else .inl (X.b e)
def atL (e : E) : ℕ → C → Space (V:=V) n C
| 0, _ => .inl (X.a e)
| i+1,c => pt X n C e i c

@[simp] theorem start (e : E) (c : C) : atL X n C e 0 c = .inl (X.a e) := rfl
@[simp] theorem finish (e : E) (c : C) : atL X n C e (n e+1) c = .inl (X.b e) := by
  simp [atL,pt]
theorem inner (e : E) (i : Fin (n e)) (c : C) :
    atL X n C e (i.val+1) c = .inr ⟨e,i,c⟩ := by simp [atL,pt,i.isLt]

def Y : G (Space (V:=V) n C) (Index n C) :=
  ⟨fun j => atL X n C j.1 j.2.1.val j.2.2.1,
   fun j => atL X n C j.1 (j.2.1.val+1) j.2.2.2,fun _ => 1⟩

theorem steps (f : ℕ → C → ℝ) (c : C) (q : ℝ) (m : ℕ)
    (h : ∀ i < m, ∀ a b, |f i a-f (i+1) b| ≤ q) (d : C) (hd : m = 0 → c = d) :
    |f 0 c - f m d| ≤ m*q := by
  induction m generalizing d with
  | zero => simp [hd rfl]
  | succ m ih =>
    have l := ih (fun i hi => h i (by omega)) c (fun _ => rfl)
    push_cast
    linarith [abs_sub_le (f 0 c) (f m c) (f (m+1) d),h m (by omega) c d]

theorem conn [Nonempty C] (g : Good X) : (Y X n C).Joined := by
  intro f h
  let c := Classical.arbitrary C
  have p (e : E) (i : ℕ) (hi : i ≤ n e+1) (b : C) :
      f (atL X n C e i b) = f (.inl (X.a e)) := by
    induction i generalizing b with
    | zero => rfl
    | succ i ih =>
      exact (h ⟨e,⟨i,hi⟩,c,b⟩).symm.trans (ih (by omega) c)
  have old := g.conn (fun x => f (.inl x)) (fun e => by simpa using (p e _ le_rfl c).symm)
  have rep (x : Space (V:=V) n C) : ∃ v, f x = f (.inl v) := by
    rcases x with v|⟨e,i,b⟩
    · exact ⟨v,rfl⟩
    exact ⟨X.a e,by rw [← inner]; exact p e _ (by omega) b⟩
  intro x y
  obtain ⟨a,ha⟩ := rep x
  obtain ⟨b,hb⟩ := rep y
  exact ha.trans ((old a b).trans hb.symm)

def paint (c : V → Bool) : Space (V:=V) n C → Bool
| .inl x => c x
| .inr ⟨e,i,_⟩ => if i.val % 2 = 0 then !(c (X.a e)) else c (X.a e)

theorem colors (c : V → Bool)
    (h : ∀ e, c (X.b e) = if n e % 2 = 0 then !(c (X.a e)) else c (X.a e))
    (j : Index n C) :
    paint X n C c ((Y X n C).a j) ≠ paint X n C c ((Y X n C).b j) := by
  have aux (e : E) (i : ℕ) (hi : i ≤ n e) (a : C) :
      paint X n C c (atL X n C e (i+1) a) =
      if i % 2 = 0 then !(c (X.a e)) else c (X.a e) := by
    by_cases u : i < n e
    · simp [atL,pt,u,paint]
    have eq : i = n e := by omega
    rw [eq,finish,paint,h]
  rcases j with ⟨e,⟨i,hi⟩,a,b⟩
  change paint _ _ _ _ (atL _ _ _ e i a) ≠ paint _ _ _ _ (atL _ _ _ e (i+1) b)
  rw [aux e i (by omega)]
  cases i with
  | zero => simp [paint]
  | succ i =>
    rw [aux e i (by omega)]
    split_ifs <;> first | omega | simp

theorem valid [Nonempty C] (g : Good X) (c : V → Bool)
    (h : ∀ e, c (X.b e) = if n e % 2 = 0 then !(c (X.a e)) else c (X.a e)) :
    Good (Y X n C) ∧ UnitBi (Y X n C) := by
  have u := colors X n C c h
  exact ⟨⟨fun _ => one_pos,fun j eq => u j (congrArg _ eq),conn X n C g⟩,
    fun _ => rfl,paint X n C c,u⟩

def interp (f : V → ℝ) : Space (V:=V) n C → ℝ
| .inl x => f x
| .inr ⟨e,i,_⟩ => f (X.a e) + (i.val+1:ℝ) * ((f (X.b e)-f (X.a e)) / (n e+1:ℝ))

theorem extend (f : V → ℝ) (h : ∀ e, |f (X.a e)-f (X.b e)| ≤ (n e+1:ℝ)) :
    (Y X n C).Lip (interp X n C f) := by
  have aux (e : E) (i : ℕ) (hi : i ≤ n e+1) (a : C) :
      interp X n C f (atL X n C e i a) =
      f (X.a e) + (i:ℝ) * ((f (X.b e)-f (X.a e)) / (n e+1:ℝ)) := by
    cases i with
    | zero => simp [interp]
    | succ i =>
      by_cases u : i < n e
      · simp [atL,pt,u,interp]
      have eq : i = n e := by omega
      rw [eq,finish,interp,Nat.cast_add,Nat.cast_one,mul_div_cancel₀ _ (by positivity)]
      ring
  rintro ⟨e,⟨i,hi⟩,a,b⟩
  change |interp X n C f (atL X n C e i a) - interp X n C f (atL X n C e (i+1) b)| ≤ 1
  rw [aux e i (by omega),aux e (i+1) hi,Nat.cast_add,Nat.cast_one,
    show ∀ x y z : ℝ, x + y*z - (x+(y+1)*z) = -z by intros;ring,
    abs_neg,abs_div,abs_of_pos (by positivity : 0 < (n e+1:ℝ)),abs_sub_comm]
  exact (div_le_iff₀ (by positivity)).mpr (by simpa using h e)

theorem oldLower {A : Cuts (Space (V:=V) n C)} (l : Below (Y X n C) A)
    {s : ℝ} (hs : 0 < s) (h : ∀ e, s * X.w e ≤ (n e+1:ℝ)) :
    Below X (A.pull Sum.inl s hs) := by
  intro f hf x y
  rw [Cuts.pullD,le_div_iff₀ hs,mul_comm,← abs_of_pos hs,← abs_mul,mul_sub]
  apply l (interp X n C (fun z => s*f z))
  apply extend
  intro e
  rw [← mul_sub,abs_mul,abs_of_pos hs]
  exact (mul_le_mul_of_nonneg_left (hf e) hs.le).trans (h e)

theorem oldUpper (A : Cuts (Space (V:=V) n C)) (e : E) (c : C) (q : ℝ)
    (h : Above (Y X n C) A q) :
    A.d (.inl (X.a e)) (.inl (X.b e)) ≤ (n e+1:ℝ)*q := by
  let a := Sum.inl (β:=Σ e : E, Fin (n e) × C) (X.a e)
  have aux (i : ℕ) (hi : i ≤ n e+1) : A.d a (atL X n C e i c) ≤ i*q := by
    induction i with
    | zero => simp [a,Cuts.zero]
    | succ i ih =>
      have u : A.d (atL X n C e i c) (atL X n C e (i+1) c) ≤ q*1 :=
        h ⟨e,⟨i,hi⟩,c,c⟩
      apply (A.tri _ (atL X n C e i c) _).trans
      push_cast
      linarith [ih (by omega)]
  simpa [a] using aux _ le_rfl
end Chain
end L5
