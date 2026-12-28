import RestrictM
noncomputable section
namespace M1
open L5
open scoped Classical
variable {C J : Type} {W : G C J} {k p : ℕ} {D r : ℝ}

theorem improve [Fintype C] [Nonempty C] [Finite J] (g : Good W)
    (unit : ∀ j, W.w j = 1) (sz : 2*Fintype.card C ≤ k)
    (bad : ¬Emb W r) (w : Worst (k+2) D) : Bound k (D-r) := by
  intro q hq V E _ _ X gx wx bi
  obtain ⟨l,rad⟩ := bounded g
  let ε := (q-(D-r))/6
  have he : 0 < ε := by unfold ε;linarith
  obtain ⟨m,t⟩ := exists_nat_gt ((2*(l:ℝ)+1)*r/ε)
  let n := m+2*l+1
  have h : 2*l < n := by unfold n;omega
  obtain ⟨A,a⟩ := Apex.pick _ col (good X W n gx) (width X W n gx wx sz)
    (fun _ => rfl) (paintNet X W n) w he
  apply (extract a unit rad h bi bad).increase gx
  have b := (div_lt_iff₀ he).mp t
  have eq : (n:ℝ) = m+2*(l:ℝ)+1 := by unfold n;push_cast;rfl
  have b' : (2*(l:ℝ)+1)*r < ((n:ℝ)+1)*ε := b.trans_le
    (mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) l]) he.le)
  rw [sub_le_comm,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have e : q = D-r+6*ε := by unfold ε;ring
  rw [e]
  linarith only [b']

def L (p : ℕ) : EReal :=
  sSup {d | ∃ (C J : Type) (_ : Fintype C) (_ : Nonempty C) (_ : Finite J) (W : G C J),
    Fintype.card C ≤ p ∧ Good W ∧ Simple W ∧ (∀ j, W.w j = 1) ∧ d = distortion W}

theorem additive (a : Kind) (hp : 2 ≤ p) (hk : 2*p ≤ k) :
    T a k + L p ≤ T a (k+2) := by
  by_contra! fail
  obtain ⟨b,l,u⟩ := EReal.lt_iff_exists_real_btwn.mp fail
  have top := (Tspec a (by omega)).mp l.le
  obtain ⟨D,d,w⟩ := optimum top (by omega)
  obtain ⟨x,h,v⟩ := optimum (recurrence (by omega) w.1) (by omega)
  have low : T a k ≤ (x:EReal) := (Tspec a (by omega)).mpr v.1
  have inc : L p ≤ ((D-x:ℝ):EReal) := by
    apply sSup_le
    rintro _ ⟨C,J,fc,nc,fj,W,s,g,_,unit,rfl⟩
    by_contra! lt
    obtain ⟨r,t,z⟩ := EReal.lt_iff_exists_real_btwn.mp lt
    have tr := EReal.coe_lt_coe_iff.mp t
    have bad : ¬Emb W r := by
      intro e
      exact z.not_ge (sInf_le ⟨r,by linarith,toReal g e (by linarith),rfl⟩)
    have c := v.2 _ (improve g unit (by omega) bad w)
    linarith
  have H := add_le_add low inc
  rw [← EReal.coe_add,show x+(D-x) = D by ring] at H
  exact u.not_ge (H.trans (EReal.coe_le_coe_iff.mpr d))
end M1
