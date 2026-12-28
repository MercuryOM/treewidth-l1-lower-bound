import Charge
noncomputable section
namespace M1
open L5 Chain
open scoped Classical
variable {V E C J : Type} (X : G V E) (W : G C J) (n : ℕ)
abbrev Base (V E C : Type) (n : ℕ) := Space (V:=V) (fun _ : E => n) C
abbrev Hub (E C J : Type) (n : ℕ) := E × Fin (n+1) × (C ⊕ J)
abbrev World (V E C J : Type) (n : ℕ) := Base V E C n ⊕ Hub E C J n
abbrev rowAt (e : E) := atL X (fun _ => n) C e
def ends : C ⊕ J → Bool → C
| .inl x,_ => x
| .inr j,false => W.a j
| .inr j,true => W.b j

def near (h : Hub E C J n) (b : Bool) (i : ℕ) : Base V E C n :=
  rowAt X n h.1 i (ends W h.2.2 b)

def net : G (World V E C J n) (Hub E C J n × Bool × Bool) where
  a j := if j.2.1 then .inr j.1 else .inl (near X W n j.1 j.2.2 j.1.2.1.val)
  b j := if j.2.1 then .inl (near X W n j.1 j.2.2 (j.1.2.1.val+1)) else .inr j.1
  w _ := 1

def col {n : ℕ} : World V E C J n → Bool := Sum.isRight
theorem paintNet (j) : col ((net X W n).a j) ≠ col ((net X W n).b j) := by
  rcases j with ⟨h,(_|_),b⟩ <;> simp [net,col]

theorem good [Nonempty C] (g : Good X) : Good (net X W n) := by
  refine ⟨fun _ => one_pos,fun j eq => paintNet X W n j (congrArg col eq),?_⟩
  intro f l
  have eq (e : E) (i : Fin (n+1)) (x : C) :
      f (.inl (rowAt X n e i.val x)) = f (.inl (rowAt X n e (i.val+1) x)) :=
    (l (⟨e,i,.inl x⟩,false,false)).trans (l (⟨e,i,.inl x⟩,true,false))
  have a (e : E) (i : ℕ) (hi : i ≤ n+1) (x : C) :
      f (.inl (rowAt X n e i x)) = f (.inl (.inl (X.a e))) := by
    induction i with
    | zero => rfl
    | succ i ih => exact (eq e ⟨i,hi⟩ x).symm.trans (ih (by omega))
  have old := g.conn (fun x => f (.inl (.inl x))) (fun e => by
    have t := a e (n+1) le_rfl (Classical.arbitrary C)
    rw [rowAt,finish X (fun _ => n)] at t
    exact t.symm)
  have rep (y : World V E C J n) : ∃ x, f y = f (.inl (.inl x)) := by
    rcases y with (v|⟨e,i,x⟩)|h
    · exact ⟨v,rfl⟩
    · have t := a e (i.val+1) (by have : i.val < n := i.isLt;omega) x
      rw [rowAt,inner] at t
      exact ⟨_,t⟩
    exact ⟨_,(l (h,false,false)).symm.trans (a h.1 _ h.2.1.isLt.le _)⟩
  intro x y
  obtain ⟨u,b⟩ := rep x
  obtain ⟨v,d⟩ := rep y
  exact b.trans ((old u v).trans d.symm)

abbrev copyAt (e : E) (i : ℕ) (x : C) : World V E C J n := .inl (rowAt X n e i x)
abbrev oldPt (n : ℕ) (x : V) : World V E C J n := .inl (.inl x)

theorem chargeEdge {q η : ℝ} {A : Cuts (Bool ⊕ World V E C J n)}
    (p : Apex.Pick (net X W n) col q η A) (e : E) (j : J) :
    spanD A (oldPt n (X.a e)) (oldPt n (X.b e)) +
      ∑ i ∈ Finset.range n, spanD A (copyAt X n e (i+1) (W.a j)) (copyAt X n e (i+1) (W.b j))
      ≤ 2*((n:ℝ)+1)*(q+4*η) := by
  let z (i : ℕ) : World V E C J n := .inr (e,⟨min i n,by omega⟩,.inr j)
  apply S p (paintNet X W n) _ _ (fun i b => copyAt X n e i (ends W (.inr j) b)) z
  · intro b;rfl
  · intro b;unfold copyAt rowAt;rw [finish X (fun _ => n)]
  · intro i hi b
    exact ⟨((e,⟨i,by omega⟩,.inr j),false,b),rfl,by simp [net,z,min_eq_left hi]⟩
  intro i hi b
  exact ⟨((e,⟨i,by omega⟩,.inr j),true,b),by simp [net,z,min_eq_left hi],rfl⟩
end M1
