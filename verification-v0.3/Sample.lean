import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
noncomputable section
namespace Spread
open Finset
variable {p : ℕ}
abbrev V (p : ℕ) := Fin p
abbrev Space (p : ℕ) := Fin 20 → Equiv.Perm (V p)
abbrev Slot (p : ℕ) := Fin 20 × V p
def hit (f : Space p) (a : Slot p) := f a.1 a.2
def event (A : Finset (V p)) (T : Finset (Slot p)) : Finset (Space p) :=
  univ.filter fun f => ∀ a ∈ T, hit f a ∈ A

def exch (i : Fin 20) (x y : V p) (f : Space p) : Space p :=
  fun j => if j = i then (f j).trans (Equiv.swap x y) else f j
theorem invol (i : Fin 20) (x y : V p) (f : Space p) :
    exch i x y (exch i x y f) = f := by
  funext j
  by_cases h : j = i <;> simp [exch,h,Equiv.swap_swap,Equiv.trans_assoc]
theorem first (a : Slot p) (y : V p) (f : Space p) :
    hit (exch a.1 (hit f a) y f) a = y := by simp [hit,exch]

theorem step (A : Finset (V p)) (T : Finset (Slot p)) (a : Slot p) (ha : a ∉ T) :
    (event A (insert a T)).card * p ≤ (event A T).card * A.card := by
  let S := event A (insert a T)
  let R := event A T
  have sub : S ⊆ R := by
    simp only [S,R,event,mem_filter,mem_univ,true_and,forall_mem_insert,subset_iff]
    exact fun _ h => h.2
  let F (z : Space p × V p) := (exch a.1 (hit z.1 a) z.2 z.1,hit z.1 a)
  have bound : (S ×ˢ Aᶜ).card ≤ ((R \ S) ×ˢ A).card := by
    apply card_le_card_of_injOn F
    · rintro ⟨f,y⟩ hz
      obtain ⟨hf,hy⟩ := mem_product.mp hz
      have ok := (mem_filter.mp hf).2
      have hy' := mem_compl.mp hy
      refine mem_product.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩,ok a (mem_insert_self ..)⟩
      · rintro ⟨j,x⟩ ht
        have m := ok _ (mem_insert_of_mem ht)
        change (exch _ _ _ f j) x ∈ A
        by_cases e : j = a.1
        · have ne : f j x ≠ hit f a := by
            intro b
            subst j
            have h := (f a.1).injective b
            exact ha (by simpa [h] using ht)
          simp only [exch,ite_eq_left e,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne ne
            (show f j x ≠ y from fun h => hy' (h ▸ (show f j x ∈ A from m)))]
          exact m
        simpa only [exch,ite_eq_right e] using (show f j x ∈ A from m)
      intro h
      have u := (mem_filter.mp h).2 a (mem_insert_self ..)
      exact hy' (by simpa [F,first] using u)
    · let G (z : Space p × V p) := (exch a.1 z.2 (hit z.1 a) z.1,hit z.1 a)
      have left : Function.LeftInverse G F := by
        rintro ⟨f,y⟩
        simp only [G,F,first,invol]
      exact left.injective.injOn
  rw [card_product,card_product,card_sdiff_of_subset sub,card_compl,Fintype.card_fin] at bound
  have h : A.card ≤ p := by simpa using card_le_univ A
  have e := card_le_card sub
  change S.card * p ≤ R.card * A.card
  nlinarith [congrArg (S.card * ·) (Nat.sub_add_cancel h),congrArg (· * A.card) (Nat.sub_add_cancel e)]

def mass (p : ℕ) : ℝ := Fintype.card (Space p)
theorem event_bound (hp : 0 < p) (A : Finset (V p)) (T : Finset (Slot p)) :
    ((event A T).card : ℝ) ≤ mass p * (A.card / (p:ℝ)) ^ T.card := by
  induction T using Finset.induction_on with
  | empty => simp [event,mass]
  | @insert a T h ih =>
    have h' : ((event A (insert a T)).card : ℝ) * p ≤ (event A T).card * (A.card : ℝ) :=
      by exact_mod_cast step A T a h
    rw [card_insert_of_notMem h,pow_succ,← mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by positivity))
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    exact h'

theorem choose {d n : ℕ} (hd : d ≤ n) :
    (n.choose d : ℝ) ≤ (3 / (d:ℝ) * n) ^ d := by
  apply (single_le_sum (f:=fun i => (n.choose i : ℝ)) (fun _ _ => by positivity)
    (show d ∈ range (d+1) by simp)).trans
  apply (Real.sum_choose_le_exp_pow hd).trans
  exact pow_le_pow_left₀ (by positivity) (by gcongr;exact Real.exp_one_lt_three.le) _

def out (A : Finset (V p)) (f : Space p) :=
  ((univ ×ˢ A).filter fun a => hit f a ∉ A).card
def bad (A : Finset (V p)) : Finset (Space p) :=
  univ.filter fun f => out A f ≤ 2*A.card

theorem bad_bound (hp : 0 < p) {s : ℕ} (hs : 0 < s) (A : Finset (V p)) (ha : A.card = s) :
    ((bad A).card : ℝ) ≤ (30:ℝ)^(2*s) * (mass p * (s / (p:ℝ))^(18*s)) := by
  let U := (univ : Finset (Fin 20)) ×ˢ A
  have c : U.card = 20*s := by simp [U,ha]
  have h : bad A ⊆ (U.powersetCard (18*s)).biUnion (event A) := by
    intro f hf
    have t := (mem_filter.mp hf).2
    unfold out at t
    rw [ha] at t
    have enough : 18*s ≤ (U.filter fun a => hit f a ∈ A).card := by
      have eq := card_filter_add_card_filter_not (s:=U) (fun a => hit f a ∈ A)
      change (U.filter fun a => hit f a ∉ A).card ≤ _ at t
      rw [← add_le_add_iff_right (U.filter fun a => hit f a ∉ A).card,eq,c]
      omega
    obtain ⟨T,b,e⟩ := exists_subset_card_eq enough
    exact mem_biUnion.mpr ⟨T,mem_powersetCard.mpr ⟨b.trans (filter_subset ..),e⟩,
      mem_filter.mpr ⟨mem_univ _,fun _ u => (mem_filter.mp (b u)).2⟩⟩
  have r := (card_le_card h).trans card_biUnion_le
  apply (Nat.cast_le (α:=ℝ) |>.mpr r).trans
  rw [Nat.cast_sum]
  apply (sum_le_card_nsmul _ _ _ (fun T ht => by
    have u := event_bound hp A T
    rw [ha,(mem_powersetCard.mp ht).2] at u
    exact u)).trans
  rw [nsmul_eq_mul,card_powersetCard,c,← show 20*s-2*s = 18*s by omega,Nat.choose_symm (by omega)]
  apply mul_le_mul_of_nonneg_right _ (by unfold mass;positivity)
  apply (choose (by omega)).trans
  push_cast
  have : 0 < (s:ℝ) := by positivity
  apply le_of_eq
  congr 1
  field_simp
  ring

def sizeBad (p s : ℕ) : Finset (Space p) :=
  ((univ : Finset (V p)).powersetCard s).biUnion bad

theorem sizeBound (hp : 0 < p) {s : ℕ} (hs : 0 < s) (h : 2*s ≤ p) :
    ((sizeBad p s).card : ℝ) ≤ mass p * (1/4:ℝ)^s := by
  unfold sizeBad
  apply (Nat.cast_le (α:=ℝ) |>.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  apply (sum_le_card_nsmul _ _ _ (fun A ht => bad_bound hp hs A (mem_powersetCard.mp ht).2)).trans
  rw [nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]
  apply (mul_le_mul_of_nonneg_right (choose (show s ≤ p by omega)) (by unfold mass; positivity)).trans
  rw [pow_mul,pow_mul]
  have eq : 3/(s:ℝ)*p * 30^2 * ((s:ℝ)/p)^18 = 2700*((s:ℝ)/p)^17 := by
    field_simp
    ring
  have b : (s:ℝ)/p ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have j : 2*(s:ℝ) ≤ p := by exact_mod_cast h
    linarith
  calc
    _ = mass p * (3/(s:ℝ)*p * 30^2 * ((s:ℝ)/p)^18)^s := by simp only [mul_pow,mul_assoc,mul_left_comm,mul_comm]
    _ ≤ _ := by
      rw [eq]
      apply mul_le_mul_of_nonneg_left _ (by unfold mass;positivity)
      apply pow_le_pow_left₀ (by positivity) _ _
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b 17)
        (show (0:ℝ) ≤ 2700 by norm_num)).trans (by norm_num)



theorem sample (hp : 0 < p) : ∃ f : Space p, ∀ A : Finset (V p),
    2*A.card ≤ p → 2*A.card ≤ out A f := by
  let U (n : ℕ) := (range n).biUnion (fun i => sizeBad p (i+1))
  have b (n : ℕ) (h : 2*n ≤ p) :
      ((U n).card : ℝ) ≤ mass p * (1 - (1/4:ℝ)^n)/3 := by
    induction n with
    | zero => simp [U]
    | succ n ih =>
      have a : (U (n+1)).card ≤ (sizeBad p (n+1)).card + (U n).card := by
        unfold U
        rw [range_add_one,biUnion_insert]
        exact card_union_le ..
      have m := Nat.cast_le (α:=ℝ) |>.mpr a
      rw [Nat.cast_add] at m
      apply m.trans
      apply (add_le_add (sizeBound hp (Nat.succ_pos n) h) (ih (by omega))).trans
      rw [pow_succ]
      exact le_of_eq (by ring)
  have pos : 0 < mass p := by unfold mass;exact_mod_cast Fintype.card_pos
  have small : (U (p/2)).card < (univ : Finset (Space p)).card := by
    rw [card_univ]
    apply Nat.cast_lt (α:=ℝ) |>.mp
    apply (b (p/2) (by omega)).trans_lt
    change _ < mass p
    nlinarith [show 0 ≤ mass p * (1/4:ℝ)^(p/2) by positivity]
  obtain ⟨f,_,hf⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨f,fun A ha => ?_⟩
  by_contra! t
  apply hf
  refine mem_biUnion.mpr ⟨A.card-1,mem_range.mpr (by omega),?_⟩
  rw [show A.card-1+1 = A.card by omega]
  exact mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
    mem_filter.mpr ⟨mem_univ _,t.le⟩⟩
end Spread
