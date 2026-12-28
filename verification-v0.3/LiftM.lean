import BagsM
noncomputable section
namespace M1
open L5 Chain
open scoped Classical
variable {V E C J : Type} {X : G V E} {W : G C J} {n : ℕ}
  {q η : ℝ} {A : Cuts (Bool ⊕ World V E C J n)}

theorem force (p : Apex.Pick (net X W n) col q η A)
    (f : Base V E C n → ℝ) (z : Hub E C J n → ℝ)
    (h : ∀ j b i, i = j.2.1.val ∨ i = j.2.1.val+1 → |f (near X W n j b i)-z j| ≤ 1)
    (x y : Base V E C n) : |f x-f y| ≤ spanD A (.inl x) (.inl y) := by
  have l : (net X W n).Lip (Sum.elim f z) := by
    rintro ⟨j,(_|_),b⟩
    · exact h j b _ (.inl rfl)
    rw [abs_sub_comm];exact h j b _ (.inr rfl)
  have a := p.1 _ l (.inl x) (.inl y)
  rw [Cuts.pullD,div_one] at a
  exact a

theorem longitudinal (p : Apex.Pick (net X W n) col q η A) (bi : UnitBi X)
    (f : V → ℝ) (hf : X.Lip f) (x y : V) :
    2*((n:ℝ)+1)*|f x-f y| ≤ spanD A (oldPt n x) (oldPt n y) := by
  let F (v : V) := ((n:ℝ)+1)*f v
  let m : E → ℕ := fun _ => n
  let g := interp X m C F
  have l : (Y X m C).Lip g := by
    apply extend
    intro e
    unfold F
    rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
    exact mul_le_of_le_one_right (by positivity) ((hf e).trans_eq (bi.1 e))
  have same (e : E) (i : ℕ) (a b : C) : g (rowAt X n e i a) = g (rowAt X n e i b) := by
    cases i with
    | zero => rfl
    | succ i => by_cases u : i < n <;> simp [rowAt,atL,pt,u,g,m,interp]
  let z (j : Hub E C J n) := g (near X W n j false j.2.1.val) + g (near X W n j false (j.2.1.val+1))
  have h (j : Hub E C J n) (b : Bool) (i : ℕ) (u : i = j.2.1.val ∨ i = j.2.1.val+1) :
      |2*g (near X W n j b i)-z j| ≤ 1 := by
    have a : |g (near X W n j false j.2.1.val)-g (near X W n j false (j.2.1.val+1))| ≤ 1 :=
      l ⟨j.1,j.2.1,ends W j.2.2 false,ends W j.2.2 false⟩
    rw [show g (near X W n j b i) = g (near X W n j false i) from same _ _ _ _]
    unfold z
    rcases u with rfl|rfl <;> rw [abs_le] <;> constructor <;> linarith only [abs_le.mp a]
  rw [← abs_of_pos (by positivity : 0 < 2*((n:ℝ)+1)),← abs_mul,mul_sub,mul_assoc,mul_assoc]
  exact force p (fun v => 2*g v) z h (.inl x) (.inl y)

theorem bothMin {a b c d : ℝ} (x : |a-b| ≤ 1) (y : |c-d| ≤ 1) :
    |min a c - min b d| ≤ 1 := by
  rw [abs_le] at *
  simp only [min_def]
  split_ifs <;> constructor <;> linarith

def clip (n : ℕ) (f : C → ℝ) : Base V E C n → ℝ
| .inl _ => 0
| .inr ⟨_,i,x⟩ => min (2*f x) (min (2*(i.val+1:ℝ)) (2*((n:ℝ)-i.val)))

theorem value (f : C → ℝ) (nn : ∀ x, 0 ≤ f x) (e : E) (i : ℕ) (hi : i ≤ n+1) (x : C) :
    clip n f (rowAt X n e i x) =
      min (2*f x) (min (2*(i:ℝ)) (2*((n:ℝ)+1-i))) := by
  cases i with
  | zero => simp [clip,rowAt,show (0:ℝ) ≤ 2*f x by linarith [nn x]]; positivity
  | succ i =>
    by_cases t : i < n
    · simp [rowAt,atL,pt,t,clip]
    have eq : i = n := by omega
    subst i
    simp [rowAt,atL,pt,clip,show (0:ℝ) ≤ 2*f x by linarith [nn x]]; positivity

theorem transverse (p : Apex.Pick (net X W n) col q η A) (unit : ∀ j, W.w j = 1)
    (f : C → ℝ) (nn : ∀ x, 0 ≤ f x) (hf : W.Lip f) (e : E) (i : ℕ) (hi : i ≤ n+1)
    (mx : ∀ x, f x ≤ i ∧ f x ≤ (n:ℝ)+1-i) (x y : C) :
    2*|f x-f y| ≤ spanD A (copyAt X n e i x) (copyAt X n e i y) := by
  let z (j : Hub E C J n) := min (f (ends W j.2.2 false)+f (ends W j.2.2 true))
    (min (2*(j.2.1.val:ℝ)+1) (2*((n:ℝ)-j.2.1.val)+1))
  have a (j : C ⊕ J) (b : Bool) :
      |2*f (ends W j b)-(f (ends W j false)+f (ends W j true))| ≤ 1 := by
    rcases j with v|j
    · cases b <;> simp [ends,two_mul]
    have t := abs_le.mp ((hf j).trans_eq (unit j))
    cases b <;> simp only [ends,abs_le] <;> constructor <;> linarith
  have h (j : Hub E C J n) (b : Bool) (r : ℕ) (u : r = j.2.1.val ∨ r = j.2.1.val+1) :
      |clip n f (near X W n j b r)-z j| ≤ 1 := by
    unfold near z
    rw [value f nn _ _ (by omega)]
    apply bothMin (a _ _)
    apply bothMin <;> rcases u with rfl|rfl <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  have eq (v : C) : clip n f (rowAt X n e i v) = 2*f v := by
    rw [value f nn _ _ hi,min_eq_left (le_min (by linarith [mx v]) (by linarith [mx v]))]
  have b := force p (clip n f) z h (rowAt X n e i x) (rowAt X n e i y)
  rw [eq,eq,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at b
  exact b
end M1
