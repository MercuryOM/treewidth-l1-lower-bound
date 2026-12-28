import Far
import Minor
noncomputable section
namespace Growth
open L5 Exclusion
variable {k p r : ℕ}
def layers (p : ℕ) := ⌊Real.log ((p:ℝ)/2) / Real.log 40⌋₊
def explicit (k : ℕ) : ℝ := 1 + ((k/4:ℕ):ℝ)/20 * layers (k/4)
theorem loglarge : 0 < Real.log 40 := Real.log_pos (by norm_num)
theorem fits (hp : 2 ≤ p) : 2*40^layers p ≤ p := by
  have h : (1:ℝ) ≤ (p:ℝ)/2 := by
    have : (2:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have u : (layers p:ℝ) ≤ Real.log ((p:ℝ)/2)/Real.log 40 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg h) loglarge.le)
  rw [le_div_iff₀ loglarge,← Real.log_pow] at u
  have b := (Real.log_le_log_iff (by positivity) (by linarith)).mp u
  have : 2*(40:ℝ)^layers p ≤ p := by linarith
  exact_mod_cast this

theorem lemma7 (hp : 2 ≤ p) :
    ∃ f : Spread.Space p, Good (Spread.net f) ∧ Simple (Spread.net f) ∧
      (∀ e, (Spread.net f).w e = 1) ∧
      (∀ x, (Spread.nb f x).card ≤ 40 ∧ ∀ y, Adj (Spread.net f) x y → y ∈ Spread.nb f x) ∧
      (((layers p:ℝ)/20:ℝ):EReal) ≤ distortion (Spread.net f) :=
  Spread.witness hp (fits hp)

theorem width (a : Kind) (hk : 8 ≤ k) : (explicit k : EReal) ≤ T a k := by
  have h : 2 ≤ k/4 := by omega
  have e := M1.quarter a hk (Spread.logBound h (fits h))
  unfold explicit
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact e

theorem minor (hr : 10 ≤ r) : (explicit (r-2) : EReal) ≤ U r :=
  (width .weighted (by omega)).trans (transfer _ (by omega))

theorem finite (hk : 8 ≤ k) {q : ℝ} (h : q < explicit k) :
    ∃ (V E : Type) (_ : Finite V) (_ : Finite E) (X : G V E),
      Nonempty V ∧ Good X ∧ Width X k ∧ Simple X ∧ UnitBi X ∧
      (q:EReal) < distortion X ∧ ∀ r, k+1 < r → IsEmpty (Model X r) := by
  have a : 2 ≤ k/4 := by omega
  obtain ⟨f,g,s,u,_⟩ := lemma7 a
  let : NeZero (k/4) := ⟨by omega⟩
  have m : (1:EReal) ≤ distortion (Spread.net f) := by
    apply le_sInf
    rintro _ ⟨q,hq,_,rfl⟩
    simpa using EReal.coe_le_coe_iff.mpr hq
  have z : ((1:ℝ):EReal) ≤ M1.L (k/4) := by
    rw [EReal.coe_one]
    exact m.trans (le_sSup ⟨_,_,inferInstance,inferInstance,inferInstance,
      Spread.net f,by simp,g,s,u,rfl⟩)
  have one : ((1:ℝ):EReal) < T .bipartite k :=
    (EReal.coe_lt_coe_iff.mpr (by
      have j : (2:ℝ) ≤ ((k/4:ℕ):ℝ) := by exact_mod_cast a
      linarith : (1:ℝ) < 1+((k/4:ℕ):ℝ)*1)).trans_le (M1.quarter _ hk z)
  have b := max_lt ((EReal.coe_lt_coe_iff.mpr h).trans_le (width .bipartite hk)) one
  obtain ⟨_,⟨V,E,f,g,X,good,w,bi,rfl⟩,lt⟩ := lt_sSup_iff.mp b
  cases isEmpty_or_nonempty V with
  | inr n => exact ⟨V,E,f,g,X,n,good,w,bi.1,bi.2,(le_max_left ..).trans_lt lt,
      fun _ h => excluded w h⟩
  | inl e =>
    have small : distortion X ≤ ((1:ℝ):EReal) := by
      apply sInf_le
      refine ⟨1,le_rfl,toReal good ?_ zero_le_one,rfl⟩
      refine ⟨⟨Unit,inferInstance,fun _ => 0,fun _ => le_rfl,fun _ _ => false⟩,
        fun _ _ x => isEmptyElim x,fun j => isEmptyElim (X.a j)⟩
    exact (((le_max_right ..).trans_lt lt).not_ge small).elim


theorem finiteMinor (hr : 10 ≤ r) {q : ℝ} (h : q < explicit (r-2)) :
    ∃ (V E : Type) (_ : Finite V) (_ : Finite E) (X : G V E),
      Nonempty V ∧ Good X ∧ Simple X ∧ UnitBi X ∧ IsEmpty (Model X r) ∧
      (q:EReal) < distortion X := by
  obtain ⟨V,E,f,g,X,n,a,_,s,u,t,b⟩ := finite (by omega) h
  exact ⟨V,E,f,g,X,n,a,s,u,b r (by omega),t⟩

def factor := 1 / (480 * Real.log 40)
theorem factor_pos : 0 < factor := div_pos one_pos (mul_pos (by norm_num) loglarge)

theorem asymptotic (hk : 320 ≤ k) (hr : k ≤ r) (hi : r ≤ k+2) :
    factor * ((r:ℝ)*Real.log r) ≤ explicit k := by
  let p := k/4
  have h : 80 ≤ p := by unfold p;omega
  have h' : (80:ℝ) ≤ p := by exact_mod_cast h
  have m : (r:ℝ) ≤ 8*p := by
    exact_mod_cast (show r ≤ 8*p by unfold p;omega)
  have lp : 0 < (p:ℝ)/2 := by linarith
  have b : Real.log 40 ≤ Real.log ((p:ℝ)/2) := Real.log_le_log (by norm_num) (by linarith)
  have u : 1 ≤ (layers p : ℝ) := by
    have t : (1:ℕ) ≤ layers p :=
      Nat.le_floor ((le_div_iff₀ loglarge).mpr (by push_cast;linarith))
    exact_mod_cast t
  have a := Nat.lt_floor_add_one (Real.log ((p:ℝ)/2)/Real.log 40)
  change _ < (layers p:ℝ) + 1 at a
  rw [div_lt_iff₀ loglarge] at a
  have z : 0 < (r:ℝ) := by exact_mod_cast (show 0 < r by omega)
  have e : Real.log r ≤ 3*(layers p:ℝ)*Real.log 40 := by
    have d := Real.log_le_log z (show (r:ℝ) ≤ 40*((p:ℝ)/2) by linarith)
    rw [Real.log_mul (by norm_num) lp.ne'] at d
    linarith [mul_le_mul_of_nonneg_right u loglarge.le]
  have nn := Real.log_nonneg (show 1 ≤ (r:ℝ) by exact_mod_cast (show 1 ≤ r by omega))
  have w := mul_le_mul m e nn (by positivity)
  change 1/(480*Real.log 40)*_ ≤ 1 + (p:ℝ)/20*layers p
  rw [one_div,inv_mul_eq_div,div_le_iff₀ (mul_pos (by norm_num) loglarge)]
  linarith only [w,loglarge]

def Omega (Y : ℕ → EReal) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ((c*((n:ℝ)*Real.log n):ℝ):EReal) ≤ Y n

theorem widthGrowth (a : Kind) : Omega (T a) :=
  ⟨factor,factor_pos,320,fun k hk =>
    (EReal.coe_le_coe_iff.mpr (asymptotic hk le_rfl (by omega))).trans (width a (by omega))⟩

theorem minorGrowth : Omega U :=
  ⟨factor,factor_pos,322,fun r hr =>
    (EReal.coe_le_coe_iff.mpr (asymptotic (k:=r-2) (by omega) (by omega) (by omega))).trans
      (minor (by omega))⟩
end Growth
