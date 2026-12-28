import Interface
noncomputable section
namespace L5
open scoped Classical
variable {V E : Type} {k n : ℕ} {D : ℝ}

theorem telescope (A : Cuts V) (v : ℕ → Signs A) (d : ℕ → ℝ) (q : ℝ)
    (h0 : d 0 = 0) (h1 : d (n+1) = 0)
    (step : ∀ i ≤ n, gap A (v i) (v (i+1)) + (d i + d (i+1))/2 ≤ q)
    (inside : ∀ i < n, 2 ≤ d (i+1)) :
    gap A (v 0) (v (n+1)) + 2*n ≤ (n+1:ℝ)*q := by
  have aux (i : ℕ) (hi : i ≤ n) :
      gap A (v 0) (v (i+1)) + d (i+1)/2 + 2*i ≤ (i+1:ℝ)*q := by
    induction i with
    | zero =>
      have m := step 0 hi
      rw [h0] at m
      simpa using m
    | succ i ih =>
      push_cast
      linarith only [step (i+1) hi,inside i hi,ih (by omega),triangle A (v 0) (v (i+1)) (v (i+1+1))]
  simpa [h1] using aux n le_rfl

def gain (n : ℕ) : ℝ := 2*n/(n+1:ℝ)

namespace Chain
variable (X : G V E) (n : ℕ)
abbrev double := Y X (fun _ => n) Bool
abbrev layer (e : E) := atL X (fun _ => n) Bool e

theorem doubleGood (g : Good X) (bi : UnitBi X) :
    Good (double X n) ∧ UnitBi (double X n) := by
  obtain ⟨_,c,h⟩ := bi
  by_cases r : n % 2 = 0
  · apply valid X _ _ g c
    intro e
    have ne := h e
    cases l : c (X.a e) <;> cases u : c (X.b e) <;> simp_all
  exact valid X _ _ g (fun _ => false) (by simp [r])

theorem loss {q η : ℝ} {c : Space (V:=V) (fun _ : E => n) Bool → Bool}
    {A : Cuts (Bool ⊕ Space (V:=V) (fun _ : E => n) Bool)}
    (p : Apex.Pick (double X n) c q η A)
    (col : ∀ e, c ((double X n).a e) ≠ c ((double X n).b e)) (e : E) :
    A.d (.inr (.inl (X.a e))) (.inr (.inl (X.b e))) + 2*n ≤ (n+1:ℝ)*(q+4*η) := by
  let a := layer X n e
  let v (i : ℕ) := Apex.viewBit A c (a i false) (a i true)
  let d (i : ℕ) := A.d (.inr (a i false)) (.inr (a i true))
  have start' (b : Bool) : a 0 b = .inl (X.a e) := rfl
  have end' (b : Bool) : a (n+1) b = .inl (X.b e) := finish X (fun _ => n) Bool e b
  have steps' (i : ℕ) (hi : i ≤ n) :
      gap A (v i) (v (i+1)) + (d i + d (i+1))/2 ≤ q+4*η :=
    Apex.interface p col (a i) (a (i+1)) (fun b u => ⟨⟨e,⟨i,by change i < n+1;omega⟩,b,u⟩,rfl,rfl⟩)
  have h (i : ℕ) (hi : i < n) : 2 ≤ d (i+1) := by
    apply Apex.splitCost p (fun _ => rfl) col
    · simp [a,layer,atL,pt,hi]
    have ne (b : Bool) : c (a i false) ≠ c (a (i+1) b) := col ⟨e,⟨i,by change i < n+1;omega⟩,false,b⟩
    have aux (x y z : Bool) (u : x ≠ y) (r : x ≠ z) : y = z := by
      cases x <;> cases y <;> cases z <;> simp_all
    exact aux _ _ _ (ne _) (ne _)
  have m := telescope A v d _ (by simp [d,start',Cuts.zero]) (by simp [d,end',Cuts.zero]) steps' h
  simp only [v,Apex.viewBit,start',end',same] at m
  exact m

theorem extract (bi : UnitBi X) {q η : ℝ} {c : Space (V:=V) (fun _ : E => n) Bool → Bool}
    {A : Cuts (Bool ⊕ Space (V:=V) (fun _ : E => n) Bool)}
    (p : Apex.Pick (double X n) c q η A)
    (col : ∀ e, c ((double X n).a e) ≠ c ((double X n).b e)) :
    Emb X (q+4*η-gain n) := by
  have pos : 0 < (n+1:ℝ) := by positivity
  refine ⟨_,oldLower X (fun _ => n) Bool p.1 pos (fun e => by simp [bi.1]),?_⟩
  intro e
  rw [Cuts.pullD,Cuts.pullD,div_one,bi.1,mul_one,div_le_iff₀ pos]
  unfold gain
  rw [sub_mul,div_mul_cancel₀ _ pos.ne']
  linarith only [loss X n p col e]
end Chain

open Chain
def Admissible (k n : ℕ) :=
  ∀ (V E : Type) [Finite E] (X : G V E), Good X → Width X k → Width (double X n) k

theorem large (h : 4 ≤ k) (n : ℕ) : Admissible k n := by
  intro V E _ X g w
  exact assemble X (fun _ => n) Bool w (fun e => ⟨_,long X _ Bool e g (by simpa using h)⟩)

theorem improve (w : Worst (k+2) D) (a : Admissible k n) : Bound k (D-gain n) := by
  intro q hq V E _ _ X g wid bi
  obtain ⟨gy,u,c,col⟩ := doubleGood X n g bi
  let ε := (q-(D-gain n))/5
  have he : 0 < ε := by unfold ε;linarith
  obtain ⟨A,p⟩ := Apex.pick _ c gy (a V E X g wid) u col w he
  exact (extract X n bi p col).increase g (by unfold ε;linarith)

theorem recurrence (h : 4 ≤ k) (u : Bound (k+2) D) : Bound k (D-2) := by
  obtain ⟨r,le,w⟩ := optimum u (by omega)
  intro q hq
  have pos : 0 < q-D+2 := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (2/(q-D+2))
  have t := (div_lt_iff₀ pos).mp hn
  apply improve w (large h n) q
  change r - gain n < q
  rw [sub_lt_comm,gain,lt_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right le (show (0:ℝ) ≤ n by positivity)]
end L5
