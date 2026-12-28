import Cuts
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
noncomputable section
namespace L5.Sweep
open scoped Classical
open MeasureTheory
variable {V : Type} [Fintype V] (f : V → ℝ)

def mass (S : Finset V) :=
  if h : S.Nonempty ∧ Sᶜ.Nonempty then max (S.inf' h.1 f - Sᶜ.sup' h.2 f) 0 else 0

theorem nonneg (S : Finset V) : 0 ≤ mass f S := by
  unfold mass
  split
  · exact le_max_right ..
  exact le_rfl

theorem strict {S : Finset V} (p : 0 < mass f S) (x y : V) (hx : x ∈ S) (hy : y ∉ S) :
    f y < f x := by
  have a : S.Nonempty ∧ Sᶜ.Nonempty := ⟨⟨x,hx⟩,⟨y,Finset.mem_compl.mpr hy⟩⟩
  rw [mass,dite_eq_left a] at p
  have b := (lt_max_iff.mp p).resolve_right (lt_irrefl _)
  exact (Finset.le_sup' f (Finset.mem_compl.mpr hy)).trans_lt
    ((sub_pos.mp b).trans_le (Finset.inf'_le f hx))

def part (x y : V) (S : Finset V) := if x ∈ S ∧ y ∉ S then mass f S else 0
def between (x y : V) := Finset.univ.filter (fun z => f y < f z ∧ f z < f x)
theorem memBet {x y z : V} : z ∈ between f x y ↔ f y < f z ∧ f z < f x := by
  simp [between]

theorem adjacent (x y : V) (h : f y < f x) (empty : ¬(between f x y).Nonempty) :
    ∑ S, part f x y S = f x - f y := by
  let U := Finset.univ.filter (fun z => f x ≤ f z)
  have mem (z : V) : z ∈ U ↔ f x ≤ f z := by simp [U]
  have low (z : V) (a : z ∉ U) : f z ≤ f y := by
    by_contra! b
    exact empty ⟨z,(memBet f).mpr ⟨b,lt_of_not_ge (mt (mem z).mpr a)⟩⟩
  have hx := (mem x).mpr le_rfl
  have hy := mt (mem y).mp h.not_ge
  have hc := Finset.mem_compl.mpr hy
  have p : U.Nonempty ∧ Uᶜ.Nonempty := ⟨⟨x,hx⟩,⟨y,hc⟩⟩
  rw [Finset.sum_eq_single U]
  · have i : U.inf' p.1 f = f x := le_antisymm (Finset.inf'_le f hx)
      (Finset.le_inf' p.1 f (fun z hz => (mem z).mp hz))
    have j : Uᶜ.sup' p.2 f = f y := le_antisymm
      (Finset.sup'_le p.2 f (fun z hz => low z (Finset.mem_compl.mp hz))) (Finset.le_sup' f hc)
    rw [part,ite_eq_left ⟨hx,hy⟩,mass,dite_eq_left p,i,j,max_eq_left (sub_nonneg.mpr h.le)]
  · intro S _ ne
    unfold part
    split
    · rename_i r
      refine le_antisymm (le_of_not_gt ?_) (nonneg f S)
      intro pos
      apply ne
      ext z
      constructor
      · intro u
        by_contra v
        exact (strict f pos z y u r.2).not_ge (low z v)
      intro v
      by_contra u
      exact (strict f pos x z r.1 u).not_ge ((mem z).mp v)
    rfl
  simp

theorem directed (x y : V) (h : f y < f x) : ∑ S, part f x y S = f x - f y := by
  by_cases empty : (between f x y).Nonempty
  · obtain ⟨z,hz⟩ := empty
    obtain ⟨a,b⟩ := (memBet f).mp hz
    have sub1 : between f x z ⊂ between f x y := by
      apply (Finset.ssubset_iff_of_subset ?_).mpr
      · exact ⟨z,hz,by simp [memBet]⟩
      intro i hi
      obtain ⟨u,v⟩ := (memBet f).mp hi
      exact (memBet f).mpr ⟨a.trans u,v⟩
    have sub2 : between f z y ⊂ between f x y := by
      apply (Finset.ssubset_iff_of_subset ?_).mpr
      · exact ⟨z,hz,by simp [memBet]⟩
      intro i hi
      obtain ⟨u,v⟩ := (memBet f).mp hi
      exact (memBet f).mpr ⟨u,v.trans b⟩
    have eq (S : Finset V) : part f x y S = part f x z S + part f z y S := by
      rcases (nonneg f S).eq_or_lt with u|pos
      · simp [part,← u]
      by_cases v : z ∈ S
      · have m : x ∈ S := by
          by_contra u
          exact b.not_gt (strict f pos z x v u)
        simp [part,v,m]
      have m : y ∉ S := fun u => a.not_gt (strict f pos y z u v)
      simp [part,v,m]
    simp_rw [eq]
    rw [Finset.sum_add_distrib,directed x z b,directed z y a]
    ring
  exact adjacent f x y h empty
termination_by (between f x y).card
decreasing_by all_goals apply Finset.card_lt_card;assumption

def sign (S : Finset V) (x : V) := decide (x ∈ S)
theorem scalar (x y : V) :
    (∑ S, mass f S * delta (sign S x) (sign S y)) = |f x-f y| := by
  have split (S : Finset V) : mass f S * delta (sign S x) (sign S y) =
      part f x y S + part f y x S := by
    by_cases a : x ∈ S <;> by_cases b : y ∈ S <;> norm_num [sign,part,a,b,delta,bit]
  have zero (u v : V) (h : f u ≤ f v) : ∑ S, part f u v S = 0 := by
    apply Finset.sum_eq_zero
    intro S _
    unfold part
    split
    · rename_i a
      exact le_antisymm (le_of_not_gt fun pos => h.not_gt (strict f pos _ _ a.1 a.2)) (nonneg ..)
    rfl
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  rcases lt_trichotomy (f x) (f y) with h|h|h
  · rw [zero x y h.le,directed f y x h,zero_add,abs_sub_comm,abs_of_pos (sub_pos.mpr h)]
  · rw [zero x y h.le,zero y x h.ge,h];simp
  rw [zero y x h.le,directed f x y h,add_zero,abs_of_pos (sub_pos.mpr h)]
end L5.Sweep
