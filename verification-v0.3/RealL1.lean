import Sweep
import Metric
noncomputable section
namespace L5
open scoped Classical
open MeasureTheory
variable {V E : Type}
universe u

namespace Sweep
variable [Fintype V] {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    (F : V → Ω → ℝ) (hf : ∀ v, Integrable (F v) μ)

include hf in
theorem integrableMass (S : Finset V) :
    Integrable (fun ω => mass (fun v => F v ω) S) μ := by
  have both (s : Finset V) (h : s.Nonempty) :
      Integrable (fun ω => s.inf' h (fun v => F v ω)) μ ∧
      Integrable (fun ω => s.sup' h (fun v => F v ω)) μ := by
    induction s using Finset.induction_on with
    | empty => simp at h
    | @insert a s ha ih =>
      rcases s.eq_empty_or_nonempty with rfl|hs
      · simpa using hf a
      simp only [Finset.inf'_insert hs,Finset.sup'_insert hs]
      exact ⟨(hf a).inf (ih hs).1,(hf a).sup (ih hs).2⟩
  by_cases h : S.Nonempty ∧ Sᶜ.Nonempty
  · simp only [mass,dite_eq_left h]
    exact ((both S h.1).1.sub (both _ h.2).2).sup (integrable_zero ..)
  simp [mass,h]

theorem represent (f : V → Lp ℝ 1 μ) : ∃ C : Cuts V, ∀ x y, C.d x y = dist (f x) (f y) := by
  let w (S : Finset V) (ω : Ω) := mass (fun v => f v ω) S
  have hw (S) : Integrable (w S) μ :=
    integrableMass (fun v => ⇑(f v)) (fun v => L1.integrable_coeFn _) S
  let C : Cuts V := ⟨Finset V,inferInstance,fun S => ∫ ω, w S ω ∂μ,
    fun _ => integral_nonneg (fun _ => nonneg ..),sign⟩
  refine ⟨C,?_⟩
  intro x y
  rw [L1.dist_eq_integral_dist]
  have eq (a : Ω) : dist (f x a) (f y a) = ∑ S, w S a * delta (sign S x) (sign S y) :=
    (Real.dist_eq ..).trans (scalar (fun v => f v a) x y).symm
  simp_rw [eq]
  rw [integral_finsetSum _ (fun S _ => (hw S).mul_const _)]
  simp only [integral_mul_const]
  rfl
end Sweep

theorem Cuts.realize (C : Cuts V) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : V → Lp ℝ 1 μ),
      ∀ x y, C.d x y = dist (f x) (f y) := by
  let _ : MeasurableSpace C.I := ⊤
  let _ : MeasurableSingletonClass C.I := ⟨fun _ => trivial⟩
  let μ : Measure C.I := Measure.count
  let F (v : V) (i : C.I) := C.w i * bit (C.c i v)
  have h (v : V) : Integrable (F v) μ := by simp [μ]
  refine ⟨C.I,_,μ,fun v => (h v).toL1 _,?_⟩
  intro x y
  rw [L1.dist_eq_integral_dist]
  have eq : (fun i => dist ((h x).toL1 _ i) ((h y).toL1 _ i)) =ᵐ[μ]
      (fun i => dist (F x i) (F y i)) := by
    filter_upwards [(h x).coeFn_toL1,(h y).coeFn_toL1] with i a b
    rw [a,b]
  rw [integral_congr_ae eq,integral_count]
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.dist_eq]
  unfold F
  rw [← mul_sub,abs_mul,abs_of_nonneg (C.nn i)]
  rfl

def RealEmb (X : G V E) (q : ℝ) :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : V → Lp ℝ 1 μ),
    ∀ x y, shortest X x y ≤ dist (f x) (f y) ∧ dist (f x) (f y) ≤ q * shortest X x y

theorem fromReal [Finite V] {X : G V E} {q : ℝ} (g : Good X) (h : RealEmb.{u} X q)
    (hq : 0 ≤ q) : Emb X q := by
  let := Fintype.ofFinite V
  obtain ⟨Ω,m,μ,f,r⟩ := h
  obtain ⟨C,a⟩ := Sweep.represent f
  refine ⟨C,(metricForm g C hq).mpr ?_⟩
  intro x y
  rw [a]
  exact r x y

theorem toReal {X : G V E} {q : ℝ} (g : Good X) (h : Emb X q) (hq : 0 ≤ q) :
    RealEmb.{0} X q := by
  obtain ⟨C,l,r⟩ := h
  obtain ⟨Ω,m,μ,f,a⟩ := C.realize
  refine ⟨Ω,m,μ,f,?_⟩
  intro x y
  rw [← a]
  exact (metricForm g C hq).mp ⟨l,r⟩ x y
end L5
