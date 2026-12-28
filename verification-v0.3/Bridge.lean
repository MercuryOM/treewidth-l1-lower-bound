import Growth
noncomputable section
open L5 Exclusion Growth
open scoped Classical
namespace Independent
variable {V E : Type} {X : G V E}

theorem feasible [Finite V] [Nonempty V] (g : Good X) :
    ∃ q : ℝ, 1 ≤ q ∧ RealEmb.{0} X q := by
  letI := Fintype.ofFinite V
  let C : Cuts V := ⟨V × Finset V, inferInstance,
    fun i => Sweep.mass (shortest X i.1) i.2,
    fun _ => Sweep.nonneg .., fun i => Sweep.sign i.2⟩
  have eq (x y : V) :
      C.d x y = ∑ v : V, |shortest X v x - shortest X v y| := by
    unfold Cuts.d
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun i _ => Sweep.scalar (shortest X i) x y)
  have one : (1:ℝ) ≤ Fintype.card V := by exact_mod_cast Fintype.card_pos
  refine ⟨_,one,toReal g ⟨C,?_,?_⟩ (by linarith)⟩
  · intro f h x y
    rw [eq]
    apply (lipBound g h x y).trans
    have u := Finset.single_le_sum (f:=fun v => |shortest X v x - shortest X v y|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ x)
    rw [shortest_zero g,zero_sub,abs_neg] at u
    exact (le_abs_self _).trans u
  · intro e
    rw [eq]
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun v _ => distanceLip g v e)).trans
    simp

theorem finiteValue [Finite V] [Nonempty V] (g : Good X) :
    1 ≤ distortion X ∧ distortion X < ⊤ := by
  obtain ⟨q,h,e⟩ := feasible g
  constructor
  · apply le_sInf
    rintro _ ⟨r,a,_,rfl⟩
    simpa using EReal.coe_le_coe_iff.mpr a
  exact (sInf_le (s:={d | ∃ t : ℝ, 1 ≤ t ∧ RealEmb.{0} X t ∧ d = (t:EReal)})
    ⟨q,h,e,rfl⟩).trans_lt (EReal.coe_lt_top q)

-- Both classes below insist on nonempty finite graphs with finite distortion.
def values (P : ∀ {A B : Type}, G A B → Prop) : Set EReal :=
  {d | ∃ (A B : Type) (_ : Finite A) (_ : Finite B) (Y : G A B),
    Nonempty A ∧ Good Y ∧ Simple Y ∧ UnitBi Y ∧ P Y ∧ d = distortion Y ∧ d < ⊤}
def W (k : ℕ) := sSup (values (fun Y => Width Y k))
def K (r : ℕ) := sSup (values (fun Y => IsEmpty (Model Y r)))

theorem lowerW {k : ℕ} (h : 8 ≤ k) : (explicit k : EReal) ≤ W k := by
  by_contra! a
  obtain ⟨q,u,v⟩ := EReal.lt_iff_exists_real_btwn.mp a
  obtain ⟨A,B,fa,fb,Y,n,g,w,s,b,l,_⟩ := Growth.finite h (EReal.coe_lt_coe_iff.mp v)
  have d : distortion Y ≤ W k :=
    le_sSup ⟨A,B,fa,fb,Y,n,g,s,b,w,rfl,(finiteValue g).2⟩
  exact u.not_ge (l.le.trans d)

theorem lowerK {r : ℕ} (h : 10 ≤ r) : (explicit (r-2) : EReal) ≤ K r := by
  by_contra! a
  obtain ⟨q,u,v⟩ := EReal.lt_iff_exists_real_btwn.mp a
  obtain ⟨A,B,fa,fb,Y,n,g,s,b,w,l⟩ := Growth.finiteMinor h (EReal.coe_lt_coe_iff.mp v)
  have d : distortion Y ≤ K r :=
    le_sSup ⟨A,B,fa,fb,Y,n,g,s,b,w,rfl,(finiteValue g).2⟩
  exact u.not_ge (l.le.trans d)

theorem both : Omega W ∧ Omega K :=
  ⟨⟨factor,factor_pos,320,fun k hk =>
    (EReal.coe_le_coe_iff.mpr (asymptotic hk le_rfl (by omega))).trans (lowerW (by omega))⟩,
   ⟨factor,factor_pos,322,fun r hr =>
    (EReal.coe_le_coe_iff.mpr (asymptotic (k:=r-2) (by omega) (by omega) (by omega))).trans
      (lowerK (by omega))⟩⟩
#print axioms both
end Independent
