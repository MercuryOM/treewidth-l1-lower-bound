import Simple
import Mathlib.Data.EReal.Operations
noncomputable section
namespace L5
open scoped Classical

def distortion {V E : Type} (X : G V E) : EReal :=
  sInf {d | ∃ q : ℝ, 1 ≤ q ∧ RealEmb.{0} X q ∧ d = (q : EReal)}

def T (a : Kind) (k : ℕ) : EReal :=
  sSup {d | ∃ (V E : Type) (_ : Finite V) (_ : Finite E) (X : G V E),
    Good X ∧ Width X k ∧ Family a X ∧ d = distortion X}

def target (k : ℕ) : ℝ := if k % 2 = 0 then (k:ℝ)-1 else (k:ℝ)-5/3
variable {k : ℕ} {D : ℝ}

theorem Tspec (a : Kind) (hk : 2 ≤ k) : T a k ≤ (D : EReal) ↔ Bound k D := by
  rw [← semantics a hk]
  constructor
  · intro h q hq V E fv fe X g w m
    have b : distortion X ≤ T a k := le_sSup ⟨V,E,fv,fe,X,g,w,m,rfl⟩
    have l := (b.trans h).trans_lt (EReal.coe_lt_coe_iff.mpr hq)
    obtain ⟨_,⟨r,p,e,rfl⟩,lt⟩ := sInf_lt_iff.mp l
    have u := EReal.coe_lt_coe_iff.mp lt
    exact toReal g ((fromReal g e (by linarith)).increase g u.le) (by linarith)
  intro h
  have b := (semantics a hk).mp h
  have one := b.one (by omega)
  apply sSup_le
  rintro _ ⟨V,E,fv,fe,X,g,w,m,rfl⟩
  by_contra! u
  obtain ⟨r,p,l⟩ := EReal.lt_iff_exists_real_btwn.mp u
  have lt := EReal.coe_lt_coe_iff.mp p
  exact l.not_ge (sInf_le ⟨r,by linarith,h r lt _ _ X g w m,rfl⟩)

theorem T_eq (a b : Kind) (hk : 2 ≤ k) : T a k = T b k := by
  have le (x y : Kind) : T x k ≤ T y k := by
    by_contra! h
    obtain ⟨r,l,u⟩ := EReal.lt_iff_exists_real_btwn.mp h
    exact u.not_ge ((Tspec x hk).mpr ((Tspec y hk).mp l.le))
  exact le_antisymm (le a b) (le b a)

theorem T_step (a : Kind) (hk : 4 ≤ k) : T a k + 2 ≤ T a (k+2) := by
  by_contra! h
  obtain ⟨r,l,u⟩ := EReal.lt_iff_exists_real_btwn.mp h
  have m := recurrence hk ((Tspec a (by omega)).mp l.le)
  have b := add_le_add_left ((Tspec a (by omega)).mpr m) (2 : EReal)
  have eq : ((r-2:ℝ) : EReal) + 2 = r := by
    have z : ((2:ℝ) : EReal) = 2 := by rw [show (2:ℝ) = 1+1 by norm_num,EReal.coe_add,EReal.coe_one];norm_num
    rw [← z,← EReal.coe_add,sub_add_cancel]
  rw [eq] at b
  exact u.not_ge b

theorem four (h : Bound 4 D) : 3 ≤ D := by
  obtain ⟨r,u,w⟩ := optimum h (by decide)
  have b := Seed.lower (improve w two)
  norm_num [gain] at b
  linarith

theorem five (h : Bound 5 D) : 10/3 ≤ D := by
  obtain ⟨r,u,w⟩ := optimum h (by decide)
  have b := Seed.lower ((improve w three).down (by decide))
  norm_num [gain] at b
  linarith

theorem parity (hk : 4 ≤ k) (h : Bound k D) : target k ≤ D := by
  induction k using Nat.strong_induction_on generalizing D with
  | ind k ih =>
    by_cases a : k = 4
    · subst k;norm_num [target];linarith [four h]
    by_cases b : k = 5
    · subst k;norm_num [target];linarith [five h]
    have w : Bound (k-2+2) D := by rw [Nat.sub_add_cancel (by omega)];exact h
    have p := ih (k-2) (by omega) (by omega) (recurrence (by omega) w)
    unfold target at *
    rw [Nat.cast_sub (by omega),show (k-2)%2 = k%2 by omega] at p
    push_cast at p
    split_ifs at * <;> linarith

theorem T_parity (a : Kind) (hk : 4 ≤ k) : (target k : EReal) ≤ T a k := by
  by_contra! h
  obtain ⟨r,l,u⟩ := EReal.lt_iff_exists_real_btwn.mp h
  exact (EReal.coe_lt_coe_iff.mp u).not_ge (parity hk ((Tspec a (by omega)).mp l.le))

theorem T_linear (a : Kind) (hk : 4 ≤ k) : (k:EReal) - 2 ≤ T a k := by
  have h : (k:ℝ)-2 ≤ target k := by unfold target;split <;> linarith
  have l := EReal.coe_le_coe_iff.mpr h
  norm_num [EReal.coe_sub] at l
  exact l.trans (T_parity a hk)

universe u
theorem witness (hk : 4 ≤ k) {q : ℝ} (hq : q < target k) :
    ∃ (V E : Type) (_ : Finite V) (_ : Finite E) (X : G V E),
      Good X ∧ Width X k ∧ Simple X ∧ UnitBi X ∧ ¬RealEmb.{u} X q := by
  by_contra! b
  have r : UB k q := by
    apply restrict.{u} (a:=.bipartite) (by omega)
    intro V E fv fe X g w m
    exact b V E fv fe X g w m.1 m.2
  exact hq.not_ge (parity hk (show Bound k q from fun _ lt V E _ _ X g w bi =>
    (r V E X g w bi).increase g lt.le))
end L5
