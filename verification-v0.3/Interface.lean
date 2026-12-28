import Apex
noncomputable section
namespace L5
open scoped Classical

def far (r a b : Bool) := if a = r then b else a
def charge (r u a b : Bool) :=
  delta a b + 4*(delta r a + delta a b + delta u b - delta r u)

set_option maxHeartbeats 2500000 in
theorem scalar (r u a b c d : Bool) :
    4 * delta (far r a b) (far u c d) + 2 * (delta a b + delta c d) ≤
    charge r u a c + charge r u a d + charge r u b c + charge r u b d := by
  cases r <;> cases u <;> cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [far,charge,delta,bit]

variable {V E : Type} (A : Cuts V)
abbrev Signs := A.I → Bool
def gap (x y : Signs A) := ∑ i, A.w i * delta (x i) (y i)
def cost (r u a b : Signs A) := ∑ i, A.w i * charge (r i) (u i) (a i) (b i)
def both (r a b : Signs A) := fun i => far (r i) (a i) (b i)
def val (x : V) : Signs A := fun i => A.c i x

theorem cost_eq (r u a b : V) :
    cost A (val A r) (val A u) (val A a) (val A b) =
    A.d a b + 4 * (A.d r a + A.d a b + A.d u b - A.d r u) := by
  simp only [cost,val,charge,Cuts.d,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,mul_left_comm (A.w _) 4]

theorem combine (r u a b c d : Signs A) :
    4 * gap A (both A r a b) (both A u c d) + 2 * (gap A a b + gap A c d) ≤
    cost A r u a c + cost A r u a d + cost A r u b c + cost A r u b d := by
  simp only [gap,both,cost,Finset.mul_sum,mul_add,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have m := mul_le_mul_of_nonneg_left (scalar (r i) (u i) (a i) (b i) (c i) (d i)) (A.nn i)
  linarith only [m]

theorem triangle (x y z : Signs A) :
    gap A x z ≤ gap A x y + gap A y z := by
  unfold gap
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le ..) (A.nn i)

@[simp] theorem same (r x : Signs A) : both A r x x = x := by
  funext i
  simp [both,far]

namespace Apex
variable {X : G V E} {c : V → Bool} {q η : ℝ} {C : Cuts (Bool ⊕ V)}

def viewBit (C : Cuts (Bool ⊕ V)) (c : V → Bool) (x y : V) :=
  both C (val C (.inl (c x))) (val C (.inr x)) (val C (.inr y))

theorem pay (p : Pick X c q η C) (col : ∀ e, c (X.a e) ≠ c (X.b e))
    (x y : V) (h : ∃ e, X.a e = x ∧ X.b e = y) :
    cost C (val C (.inl (c x))) (val C (.inl (c y))) (val C (.inr x)) (val C (.inr y))
      ≤ q + 4*η := by
  obtain ⟨e,rfl,rfl⟩ := h
  have eq : C.d (.inl (c (X.a e))) (.inl (c (X.b e))) = C.d s t := by
    have m := col e
    cases a : c (X.a e) <;> cases b : c (X.b e) <;> simp [a,b] at m
    · rfl
    exact C.comm t s
  rw [cost_eq,eq]
  exact add_le_add (p.2 e).1 (mul_le_mul_of_nonneg_left (p.2 e).2 (by norm_num))

theorem interface (p : Pick X c q η C) (col : ∀ e, c (X.a e) ≠ c (X.b e))
    (x y : Bool → V)
    (edge : ∀ a b, ∃ e, X.a e = x a ∧ X.b e = y b) :
    gap C (viewBit C c (x false) (x true)) (viewBit C c (y false) (y true)) +
      (C.d (.inr (x false)) (.inr (x true)) + C.d (.inr (y false)) (.inr (y true))) / 2 ≤ q + 4*η := by
  have ne (a b) : c (x a) ≠ c (y b) := by
    obtain ⟨e,h,j⟩ := edge a b
    rw [← h,← j]; exact col e
  have un (i j k : Bool) (h : i ≠ k) (u : j ≠ k) : i = j := by
    cases i <;> cases j <;> cases k <;> simp_all
  have xeq (a) : c (x a) = c (x false) := by
    have h := ne a false
    have j := ne false false
    exact un _ _ _ h j
  have yeq (b) : c (y b) = c (y false) := by
    have h := ne false b
    have j := ne false false
    exact un _ _ _ h.symm j.symm
  have w (a b) := pay p col _ _ (edge a b)
  have r := combine C (val C (.inl (c (x false)))) (val C (.inl (c (y false))))
    (val C (.inr (x false))) (val C (.inr (x true))) (val C (.inr (y false))) (val C (.inr (y true)))
  have z := add_le_add (add_le_add (add_le_add (w false false) (w false true)) (w true false)) (w true true)
  rw [xeq true,yeq true] at z
  have f := r.trans z
  change 4 * gap C (viewBit C c (x false) (x true)) (viewBit C c (y false) (y true)) +
    2 * (C.d (.inr (x false)) (.inr (x true)) + C.d (.inr (y false)) (.inr (y true))) ≤ _ at f
  linarith only [f]

theorem splitCost (p : Pick X c q η C) (unit : ∀ e, X.w e = 1) (col : ∀ e, c (X.a e) ≠ c (X.b e))
    {x y : V} (ne : x ≠ y) (eq : c x = c y) :
    2 ≤ C.d (.inr x) (.inr y) := by
  let f (z : V) : ℝ := if z = x then 1 else if z = y then -1 else 0
  have lip : X.Lip f := by
    intro e
    rw [unit]
    have t := col e
    unfold f
    split_ifs <;> norm_num1
    all_goals grind
  have h := p.1 _ lip x y
  rw [Cuts.pullD,div_one] at h
  norm_num [f,ne.symm] at h
  exact h
end Apex
end L5
