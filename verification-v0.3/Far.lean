import Expand
noncomputable section
namespace Spread
open Finset L5
variable {p : ℕ} (f : Space p)
def nb (x : V p) :=
  (univ.image fun i => f i x) ∪ (univ.image fun i => (f i).symm x)
theorem deg (x : V p) : (nb f x).card ≤ 40 := by
  apply (card_union_le ..).trans
  exact (Nat.add_le_add card_image_le card_image_le).trans (by simp)
theorem touches {x y : V p} (l : Link f x y) : y ∈ nb f x := by
  obtain ⟨i,h|h⟩ := l
  · exact mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,h⟩)
  exact mem_union_right _ (mem_image.mpr ⟨i,mem_univ _,(f i).symm_apply_eq.mpr h.symm⟩)

def ball (x : V p) : ℕ → Finset (V p)
  | 0 => ∅
  | n+1 => insert x ((ball x n).biUnion (nb f))
theorem size (x : V p) (n : ℕ) : 39*(ball f x n).card + 1 ≤ 40^n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    have e : (ball f x (n+1)).card ≤ (ball f x n).card * 40 + 1 := by
      rw [ball]
      apply (card_insert_le ..).trans
      exact Nat.add_le_add_right (card_biUnion_le.trans
        ((sum_le_card_nsmul _ _ 40 (fun a _ => deg f a)).trans (by simp))) _
    rw [pow_succ]
    omega

theorem close (ex : Expands f) {x y : V p} {r : ℝ} (w : Walk (net f) x y r) :
    ∀ n : ℕ, r < n → y ∈ ball f x n := by
  induction w with
  | nil =>
    rintro (_|n) h
    · simp at h
    simp [ball]
  | @fwd e r u ih =>
    rintro (_|n) h
    · change r+1 < ((0:ℕ):ℝ) at h
      have := u.nn (good f ex)
      norm_num at h;linarith
    change r+1 < ((n+1:ℕ):ℝ) at h
    push_cast at h
    rw [ball]
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨_,ih n (by linarith),touches f e.property.2⟩)
  | @rev e r u ih =>
    rintro (_|n) h
    · change r+1 < ((0:ℕ):ℝ) at h
      have := u.nn (good f ex)
      norm_num at h;linarith
    change r+1 < ((n+1:ℕ):ℝ) at h
    push_cast at h
    rw [ball]
    apply mem_insert_of_mem
    apply mem_biUnion.mpr
    refine ⟨_,ih n (by linarith),touches f ?_⟩
    obtain ⟨i,t⟩ := e.property.2
    exact ⟨i,t.symm⟩

theorem row (h : Expands f) (C : Cuts (V p)) (l : Below (net f) C)
    (n : ℕ) (b : 2*40^n ≤ p) (x : V p) :
    p * (n:ℝ) ≤ 2 * ∑ y, C.d x y := by
  let S := (ball f x n)ᶜ
  have sz : p ≤ 2*S.card := by
    unfold S;rw [card_compl,Fintype.card_fin]
    have := size f x n
    omega
  have m (y) (a : y ∈ S) : (n:ℝ) ≤ C.d x y := by
    have g := good f h
    have r := l _ (distanceLip g x) x y
    rw [shortest_zero g,zero_sub,abs_neg] at r
    apply le_trans _ ((le_abs_self _).trans r)
    apply le_csInf (reach g x y)
    intro d w
    exact le_of_not_gt fun lt => mem_compl.mp a (close f h w n lt)
  have w := (sum_le_sum m).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ S) (fun i _ _ => C.nnD x i))
  rw [sum_const,nsmul_eq_mul] at w
  have z : (p:ℝ) ≤ 2*S.card := by exact_mod_cast sz
  nlinarith [mul_le_mul_of_nonneg_right z (Nat.cast_nonneg (α:=ℝ) n)]



theorem obstruction (h : Expands f) (hp : 0 < p) (n : ℕ) (b : 2*40^n ≤ p)
    {q : ℝ} (hq : 1 ≤ q) (e : RealEmb.{0} (net f) q) : (n:ℝ)/20 ≤ q := by
  obtain ⟨C,l,u⟩ := fromReal (good f h) e (by linarith)
  have a : arcs f C.d ≤ 20 * ((p:ℝ)*q) := by
    calc
      _ ≤ ∑ _ : Fin 20, ∑ _ : V p, q := by
        apply sum_le_sum;intro i _
        apply sum_le_sum;intro x _
        rcases linked f i x with s|⟨j,⟨v,w⟩|⟨v,w⟩⟩
        · rw [← s,Cuts.zero];linarith
        · rw [← w,← v];simpa [net] using u j
        rw [← w,← v,Cuts.comm];simpa [net] using u j
      _ = _ := by simp
  have r := sum_le_sum (s:=univ) (fun x _ => row f h C l n b x)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at r
  have z : (p:ℝ)*(p*n) ≤ p*(20*((p:ℝ)*q)) :=
    r.trans ((cuts f h C).trans (mul_le_mul_of_nonneg_left a (by positivity)))
  have pp : 0 < (p:ℝ) := by positivity
  have j := le_of_mul_le_mul_left z pp
  rw [show 20*((p:ℝ)*q) = p*(20*q) by ring] at j
  linarith [le_of_mul_le_mul_left j pp]

theorem witness (hp : 2 ≤ p) {n : ℕ} (b : 2*40^n ≤ p) :
    ∃ f : Space p, Good (net f) ∧ Simple (net f) ∧ (∀ e, (net f).w e = 1) ∧
      (∀ x, (nb f x).card ≤ 40 ∧ ∀ y, Adj (net f) x y → y ∈ nb f x) ∧
      (((n:ℝ)/20:ℝ):EReal) ≤ distortion (net f) := by
  obtain ⟨f,h⟩ := sample (show 0 < p by omega)
  refine ⟨f,good f h,simple f,fun _ => rfl,fun x => ⟨deg f x,?_⟩,?_⟩
  · rintro y ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · exact touches f e.property.2
    obtain ⟨i,a⟩ := e.property.2
    exact touches f ⟨i,a.symm⟩
  apply le_sInf
  rintro _ ⟨q,hq,e,rfl⟩
  exact EReal.coe_le_coe_iff.mpr (obstruction f h (by omega) n b hq e)

theorem logBound (hp : 2 ≤ p) {n : ℕ} (b : 2*40^n ≤ p) :
    (((n:ℝ)/20:ℝ):EReal) ≤ M1.L p := by
  obtain ⟨f,g,s,u,_,d⟩ := witness hp b
  let : NeZero p := ⟨by omega⟩
  exact d.trans (le_sSup ⟨V p,Edges f,inferInstance,inferInstance,inferInstance,
    net f,by simp,g,s,u,rfl⟩)
end Spread
