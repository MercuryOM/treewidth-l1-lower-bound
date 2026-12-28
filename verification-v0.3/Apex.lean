import Glue
import Metric
noncomputable section
namespace L5
open scoped Classical
variable {V E : Type} {k : ℕ} {D : ℝ}
theorem memExtra {U : Type} {f : V → U} {b : Finset V} {S : Finset U} {z : U}
    (hz : z ∈ S) : z ∈ liftBag f S b := Finset.mem_union_right _ hz

namespace Apex
variable (X : G V E) (c : V → Bool) (B : ℝ)

def P : G (Bool ⊕ V) (Option (V ⊕ E)) where
  a
    | none => s
    | some (.inl x) => .inl (c x)
    | some (.inr e) => .inr (X.a e)
  b
    | none => t
    | some (.inl x) => .inr x
    | some (.inr e) => .inr (X.b e)
  w
    | none => 2*B+1
    | some (.inl _) => B
    | some (.inr e) => X.w e

def pot : Bool ⊕ V → ℝ
| .inl false => 0
| .inl true => 2*B+1
| .inr x => if c x then B+1 else B

theorem piece (g : Good X) (w : Width X k) (hB : 0 < B)
    (unit : ∀ e, X.w e = 1) (color : ∀ e, c (X.a e) ≠ c (X.b e)) :
    Piece (P X c B) (k+2) (2*B+1) := by
  refine ⟨⟨?_,?_,?_⟩,?_,by positivity,⟨none,rfl,rfl,rfl⟩,⟨pot c B,?_,rfl,rfl⟩⟩
  · rintro (_|(_|e))
    · change 0 < 2*B+1;positivity
    · exact hB
    exact g.pos e
  · rintro (_|(x|e)) <;> simp [P,s,t,g.diff]
  · intro f h x y
    have eq (i : Bool) : f (.inl i) = f s := by
      cases i
      · rfl
      exact (h none).symm
    have aux (v : Bool ⊕ V) : f v = f s := by
      rcases v with i|i
      · exact eq i
      exact (h (some (.inl i))).symm.trans (eq _)
    exact (aux x).trans (aux y).symm
  · obtain ⟨T,tr,all,ed⟩ := w
    let S : Finset (Bool ⊕ V) := {s,t}
    let i := Sum.inr (α:=Bool) (β:=V)
    let A := liftBag i S '' T
    have tree : Tree (k+2) A := tr.lift Sum.inr_injective (by simp [S,s,t])
    have inc (b : Finset V) (z : Bool) : Sum.inl z ∈ liftBag i S b := by
      apply memExtra
      cases z <;> simp [S,s,t]
    obtain ⟨b,hb⟩ := tr.someBag
    have pair : Pair A s t := ⟨_,Set.mem_image_of_mem _ hb,inc _ _,inc _ _⟩
    refine ⟨A,tree,?_,?_,pair⟩
    · rintro (z|x)
      · exact ⟨_,Set.mem_image_of_mem _ hb,inc _ z⟩
      obtain ⟨a,ha,hx⟩ := all x
      exact ⟨_,Set.mem_image_of_mem _ ha,memLift hx⟩
    rintro (_|(x|e))
    · exact pair
    · obtain ⟨a,ha,hx⟩ := all x
      exact ⟨_,Set.mem_image_of_mem _ ha,inc _ _,memLift hx⟩
    obtain ⟨a,ha,hx,hy⟩ := ed e
    exact ⟨_,Set.mem_image_of_mem _ ha,memLift hx,memLift hy⟩
  rintro (_|(x|e))
  · change |0-(2*B+1)| ≤ 2*B+1
    rw [zero_sub,abs_neg,abs_of_pos (by positivity : 0 < 2*B+1)]
  · cases h : c x <;> simp [P,pot,h] <;> (rw [abs_le];constructor <;> linarith)
  have u := color e
  cases l : c (X.a e) <;> cases r : c (X.b e) <;>
    simp [l,r,P,pot,unit] at u ⊢

def Pick (X : G V E) (c : V → Bool) (q η : ℝ) (A : Cuts (Bool ⊕ V)) :=
  Below X (A.pull Sum.inr 1 one_pos) ∧
  ∀ e, let x := X.a e; let y := X.b e
       A.d (.inr x) (.inr y) ≤ q ∧
       A.d (.inl (c x)) (.inr x) + A.d (.inr x) (.inr y) +
         A.d (.inl (c y)) (.inr y) - A.d s t ≤ η

theorem pick [Finite V] [Finite E] (g : Good X) (w : Width X k)
    (unit : ∀ e, X.w e = 1) (color : ∀ e, c (X.a e) ≠ c (X.b e))
    (u : Worst (k+2) D) {ε : ℝ} (he : 0 < ε) :
    ∃ A, Pick X c (D+ε) ε A := by
  obtain ⟨b,p,ext⟩ := radius g
  have h := piece X c b g w p unit color
  let L := 2*b+1
  have l : 0 < L := h.pos
  let δ := min ε (ε/(2*L))
  have dp : 0 < δ := by unfold δ;positivity
  have de : δ ≤ ε := min_le_left ..
  have dl := (le_div_iff₀ (by positivity : 0 < 2*L)).mp (show δ ≤ ε/(2*L) from min_le_right ..)
  obtain ⟨A,lo,up,st⟩ := Glue.saturate h (by omega) u
    (show D < D+δ by linarith) (show D-δ < D by linarith)
  refine ⟨A,?_,?_⟩
  · intro f hf x y
    obtain ⟨a,ha⟩ := ext f hf
    let F := Sum.elim (fun _ : Bool => a) f
    have lip : (P X c b).Lip F := by
      rintro (_|(v|e))
      · simpa [P,F,s,t] using l.le
      · exact ha v
      exact hf e
    rw [Cuts.pullD,div_one]
    exact lo F lip (.inr x) (.inr y)
  intro e
  have sp (x : V) : A.d (.inl (c x)) (.inr x) ≤ (D+δ)*b := up (some (.inl x))
  have ed : A.d (.inr (X.a e)) (.inr (X.b e)) ≤ D+δ := by
    simpa [P,unit] using up (some (.inr e))
  dsimp only
  constructor
  · linarith
  unfold L at dl
  linarith only [sp (X.a e),sp (X.b e),ed,st,dl]
end Apex
end L5
