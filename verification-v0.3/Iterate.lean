import Additive
noncomputable section
namespace M1
open L5

theorem iterate (a : Kind) {k p : ℕ} (hp : 2 ≤ p) (hk : 2*p ≤ k)
    {r : ℝ} (h : (r:EReal) ≤ L p) (m : ℕ) :
    ((1+(m:ℝ)*r:ℝ):EReal) ≤ T a (k+2*m) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,mul_zero]
    by_contra! u
    obtain ⟨x,l,t⟩ := EReal.lt_iff_exists_real_btwn.mp u
    exact (EReal.coe_lt_coe_iff.mp t).not_ge (((Tspec a (by omega)).mp l.le).one (by omega))
  | succ m ih =>
    have z := (add_le_add ih h).trans (additive a hp (show 2*p ≤ k+2*m by omega))
    rw [← EReal.coe_add] at z
    rw [show k+2*(m+1) = k+2*m+2 by omega,Nat.cast_add,Nat.cast_one,
      show 1+((m:ℝ)+1)*r = 1+m*r+r by ring]
    exact z

theorem quarter (a : Kind) {k : ℕ} (hk : 8 ≤ k) {r : ℝ} (h : (r:EReal) ≤ L (k/4)) :
    ((1+((k/4:ℕ):ℝ)*r:ℝ):EReal) ≤ T a k := by
  have z := iterate a (k:=k-2*(k/4)) (by omega) (by omega) h (k/4)
  rwa [Nat.sub_add_cancel (by omega)] at z
end M1
