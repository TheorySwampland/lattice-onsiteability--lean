import Onsiteability.BeltNet

/-!
# A valid boundary circuit passes every prescribed index test

There is no change to the original definition. Both the circuit and its
adjoint use exactly the active collar and the common bounds of the same
disk witness. The proof also covers empty windows and a zero gate range.
-/

namespace Onsiteability
variable {D : Disk} {r : ℕ} {d : Cut} {c : Cell} {C : Circuit}

theorem Cut.belt_index (hd : D.Large r)
    (hc : ValidCircuit (d.net D r c) (d.belt D r) 0 r C) :
    d.IndexOne D r c (value C) := by
  intro t
  let s := d.circle c hd
  have h : ValidCircuit s.n s.active 0 r C := hc
  have he := d.circle_step c hd r
  have w : (r:ℝ) * (8*r) ≤ buffer r / 10 := by
    unfold buffer
    nlinarith [sq_nonneg (r:ℝ)]
  have p := buffer_pos r
  have left : t-buffer r + 3*(buffer r / 10) ≤ t := by linarith
  have right : t+2*(buffer r / 10) ≤ t+buffer r := by linarith
  have len : t+buffer r+6*(buffer r/10) ≤ t-buffer r+s.period := by
    change _ ≤ _ + D.circumference
    linarith [hd.long]
  have e := he.index_one (by positivity) w h left right len
  have a := d.circle_arc c hd (t-buffer r) (buffer r)
  rw [sub_add_cancel] at a
  rw [a,d.circle_arc c hd t (buffer r)] at e
  exact e

namespace Restriction

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {F : Family G} {a : Restriction B}

/-- Eliminating a redundant check on the same chosen operators. This is
specific to the reading with an actual bounded collar circuit, after all
its active factors have been included. -/
theorem boundary_iff (hd : D.Large r) :
    a.BoundaryValid D r F s ↔ ∀ g h,
      ValidCircuit (a.cut.net D r F.cell) (a.cut.belt D r) 0 r (a.boundary g h) ∧
      value (a.boundary g h) = a.omegaBoundary D r F s g h := by
  refine ⟨fun h g k ↦ (h g k).2,fun h g k ↦ ⟨?_,h g k⟩⟩
  rw [← (h g k).2]
  exact Cut.belt_index hd (h g k).1

end Restriction
end Onsiteability
