import LiftM
noncomputable section
namespace M1
open L5
open scoped Classical
variable {V E C J : Type} {X : G V E} {W : G C J} {n l : ℕ}
  {q η r : ℝ} {A : Cuts (Bool ⊕ World V E C J n)}

def Radius (W : G C J) (l : ℕ) :=
  ∀ f, W.Lip f → ∃ a : ℝ, ∀ x, 0 ≤ f x-a ∧ f x-a ≤ l

theorem bounded [Finite C] (g : Good W) : ∃ l, Radius W l := by
  obtain ⟨B,_,h⟩ := radius g
  obtain ⟨l,u⟩ := exists_nat_gt (2*B)
  refine ⟨l,?_⟩
  intro f hf
  obtain ⟨a,b⟩ := h f hf
  exact ⟨a-B,fun x => by constructor <;> linarith [abs_le.mp (b x)]⟩

theorem center (p : Apex.Pick (net X W n) col q η A) (unit : ∀ j, W.w j = 1)
    (rad : Radius W l) (h : 2*l < n) (e : E)
    (f : C → ℝ) (hf : W.Lip f) (x y : C) :
    (2*((n:ℝ)-2*l))*|f x-f y| ≤ (joint A (copyAt X n e) n).d x y := by
  obtain ⟨a,b⟩ := rad f hf
  let g (v : C) := f v-a
  have lip : W.Lip g := by intro j;unfold g;rw [sub_sub_sub_cancel_right];exact hf j
  let d (i : ℕ) := spanD A (copyAt X n e (i+1) x) (copyAt X n e (i+1) y)
  have step (i : ℕ) (hi : i ∈ Finset.Ico l (n-l)) : 2*|f x-f y| ≤ d i := by
    obtain ⟨u,v⟩ := Finset.mem_Ico.mp hi
    have m : (l:ℝ) ≤ ↑(i+1) := by exact_mod_cast (show l ≤ i+1 by omega)
    have t : (l:ℝ) + ↑(i+1) ≤ n := by exact_mod_cast (show l+(i+1) ≤ n by omega)
    have z := transverse p unit g (fun v => (b v).1) lip e (i+1) (by omega)
      (fun v => ⟨(b v).2.trans m,by unfold g;linarith [(b v).2]⟩) x y
    unfold g at z
    rw [sub_sub_sub_cancel_right] at z
    exact z
  rw [jointD]
  have sub : Finset.Ico l (n-l) ⊆ Finset.range n := by
    intro i hi;rw [Finset.mem_range];have := Finset.mem_Ico.mp hi;omega
  have u := (Finset.sum_le_sum step).trans
    (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => show 0 ≤ d i from A.nnD _ _))
  rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub (by omega),Nat.cast_sub (by omega)] at u
  change _ ≤ ∑ i ∈ Finset.range n, d i
  linarith only [u]

theorem extract (p : Apex.Pick (net X W n) col q η A) (unit : ∀ j, W.w j = 1)
    (rad : Radius W l) (h : 2*l < n) (bi : UnitBi X) (bad : ¬Emb W r) :
    Emb X (q+4*η-((n:ℝ)-2*l)/((n:ℝ)+1)*r) := by
  have pos : 0 < 2*((n:ℝ)+1) := by positivity
  have u : 2*(l:ℝ) < n := by exact_mod_cast h
  have m : 0 < 2*((n:ℝ)-2*l) := by linarith
  refine ⟨A.pull (fun v => Sum.inr (oldPt n v)) _ pos,?_,?_⟩
  · intro f hf x y
    rw [Cuts.pullD,le_div_iff₀ pos,mul_comm]
    exact longitudinal p bi f hf x y
  intro e
  have t := transfer unit (copyAt X n e) m _ _ (chargeEdge X W n p e) (center p unit rad h e)
  rw [Cuts.pullD,bi.1,mul_one,div_le_iff₀ pos]
  by_contra! b
  apply bad
  obtain ⟨D,lo,up⟩ := t
  refine ⟨D,lo,?_⟩
  intro j
  apply (up j).trans
  rw [unit,mul_one,mul_one,div_le_iff₀ m]
  rw [sub_mul,show ((n:ℝ)-2*l)/((n:ℝ)+1)*r*(2*((n:ℝ)+1)) = r*(2*((n:ℝ)-2*l)) by
    field_simp] at b
  unfold spanD
  linarith only [b]
end M1
