import Sample
import Iterate
noncomputable section
namespace Spread
open Finset L5
variable {p : ℕ} (f : Space p)
def Expands := ∀ A : Finset (V p), 2*A.card ≤ p → 2*A.card ≤ out A f
def arcs (D : V p → V p → ℝ) := ∑ i, ∑ x, D x (f i x)
def total (D : V p → V p → ℝ) := ∑ x, ∑ y, D x y

theorem binary (h : Expands f) (A : Finset (V p)) (sm : 2*A.card ≤ p)
    (D : V p → V p → ℝ) (hd : ∀ x y, D x y =
      |(if x ∈ A then (1:ℝ) else 0) - (if y ∈ A then 1 else 0)|) :
    2 * total D ≤ p * arcs f D := by
  let u (x : V p) : ℝ := if x ∈ A then 1 else 0
  have s : ∑ x, u x = A.card := by simp [u]
  have large : total D ≤ 2 * p * (A.card : ℝ) := by
    calc
      _ ≤ ∑ x, ∑ y, (u x + u y) := by
        apply sum_le_sum;intro x _
        apply sum_le_sum;intro y _
        rw [hd];unfold u
        split_ifs <;> norm_num
      _ = _ := by simp only [sum_add_distrib,s,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum];ring
  let r (i : Fin 20) (x : V p) : ℝ := if x ∈ A ∧ f i x ∉ A then 1 else 0
  have count : (out A f : ℝ) = ∑ i, ∑ x, r i x := by
    have eq : ((univ ×ˢ A).filter fun a => hit f a ∉ A) =
        ((univ : Finset (Slot p)).filter fun a => a.2 ∈ A ∧ f a.1 a.2 ∉ A) := by
      ext a; rw [mem_filter,mem_filter,mem_product];simp [hit]
    unfold out
    rw [eq,← sum_boole]
    exact Fintype.sum_prod_type _
  have low : arcs f D = 2 * (out A f : ℝ) := by
    rw [count,mul_sum]
    apply sum_congr rfl
    intro i _
    have eq (x : V p) : D x (f i x) = 2 * r i x - u x + u (f i x) := by
      rw [hd];unfold r u
      by_cases a : x ∈ A <;> by_cases b : f i x ∈ A <;> norm_num [a,b]
    simp only [eq,sum_add_distrib,sum_sub_distrib,Equiv.sum_comp (f i) u,← mul_sum,sub_add_cancel]
  have e : 2*(A.card:ℝ) ≤ out A f := by exact_mod_cast h A sm
  rw [low]
  nlinarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) p)]

theorem single (h : Expands f) (c : V p → Bool) :
    2 * total (fun x y => delta (c x) (c y)) ≤ p * arcs f (fun x y => delta (c x) (c y)) := by
  let A := univ.filter fun x => c x = true
  by_cases a : 2*A.card ≤ p
  · apply binary f h A a
    intro x y
    simp [A,delta,bit]
  have b : 2*Aᶜ.card ≤ p := by rw [card_compl,Fintype.card_fin];omega
  apply binary f h Aᶜ b
  intro x y
  cases hx : c x <;> cases hy : c y <;> norm_num [delta,bit,A,hx,hy]

theorem cuts (h : Expands f) (C : Cuts (V p)) :
    2 * total C.d ≤ p * arcs f C.d := by
  unfold total arcs Cuts.d
  conv_lhs =>
    arg 2
    arg 2
    ext x
    rw [sum_comm]
  conv_rhs =>
    arg 2
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm,mul_sum,sum_comm (s:=univ (α:=Fin 20)),mul_sum _ _ (p:ℝ)]
  apply sum_le_sum;intro i _
  simp only [← mul_sum]
  have e := mul_le_mul_of_nonneg_left (single f h (C.c i)) (C.nn i)
  unfold total arcs at e
  linarith only [e]


def Link (x y : V p) := ∃ i, f i x = y ∨ f i y = x
abbrev Edges := {z : V p × V p // z.1 < z.2 ∧ Link f z.1 z.2}
def net : G (V p) (Edges f) := ⟨fun e => e.val.1,fun e => e.val.2,fun _ => 1⟩
theorem simple : Simple (net f) := by
  intro e d a
  rcases a with ⟨u,v⟩|⟨u,v⟩
  · exact Subtype.ext (Prod.ext u v)
  have x : (net f).a e < (net f).b e := e.property.1
  rw [u,v] at x
  exact (not_lt_of_ge d.property.1.le x).elim

theorem linked (i : Fin 20) (x : V p) :
    x = f i x ∨ Adj (net f) x (f i x) := by
  rcases lt_trichotomy x (f i x) with h|h|h
  · exact .inr ⟨⟨(x,f i x),h,i,.inl rfl⟩,.inl ⟨rfl,rfl⟩⟩
  · exact .inl h
  exact .inr ⟨⟨(f i x,x),h,i,.inr rfl⟩,.inr ⟨rfl,rfl⟩⟩

theorem good (h : Expands f) : Good (net f) := by
  refine ⟨fun _ => one_pos,fun e => e.property.1.ne,?_⟩
  intro g hg x y
  let c (a : V p) := decide (g a = g x)
  let D (a b : V p) := delta (c a) (c b)
  have u (i : Fin 20) (a : V p) : D a (f i a) = 0 := by
    have t : g a = g (f i a) := by
      rcases linked f i a with e|⟨e,⟨l,r⟩|⟨l,r⟩⟩
      · exact congrArg g e
      · rw [← r,← l];exact hg e
      rw [← r,← l];exact (hg e).symm
    simp [D,c,t,delta]
  have z : arcs f D = 0 := by simp [arcs,u]
  have b : 2*total D ≤ p*arcs f D := single f h c
  rw [z,mul_zero] at b
  have v : D x y ≤ total D := by
    apply (single_le_sum (f:=D x) (fun _ _ => abs_nonneg _) (mem_univ y)).trans
    exact single_le_sum (f:=fun a => ∑ b, D a b)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ x)
  by_contra e
  have w : D x y = 1 := by simp [D,c,Ne.symm e,bit,delta]
  linarith
end Spread
