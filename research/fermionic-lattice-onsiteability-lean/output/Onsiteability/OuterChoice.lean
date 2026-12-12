import Onsiteability.PackedMeasurement

/-!
# All disk readings admitted by one canonical cut

The product representation, the change of coordinates and the complete
table precede the arc. The chosen half circuits may be redivided. Their
actual full interval is the conjugate of the original one.
-/

noncomputable section
namespace Onsiteability
open CommonDevice

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {D : Disk} {r R : ℕ} {a : Restriction B} {s : Section e} {f : Family G}

theorem Restriction.outer_choice (he : Central e) (hf : Admissible e f)
    (hd : D.Large R) (hr : outerBound r (Nat.card B) ≤ R)
    (ha : a.Agrees D r f s) (hb : a.BoundaryValid D r f s) :
    ∃ p : Packing e a.cut D r R f.cell,
      let b := p.pack s (a.retained D r a.boundary)
      b.Agrees D R f s ∧ b.BoundaryValid D R f s ∧
      (∀ g k, b.omegaBoundary D R f s g k = act p.w (a.omegaBoundary D r f s g k)) ∧
      ∀ I : Arc, D.Long R I → ∀ i : IntervalChoice B, i.Factors a D r I f.cell →
        ∃ j : IntervalChoice B, j.Factors b D R I f.cell ∧ j.split = I.length/2 ∧
          j.cochain = i.cochain ∧
          (∀ g k, j.interval b D R I g k = act p.w (i.interval a D r I g k)) ∧
          (∀ c, i.HasDegree a D r I f.cell c → j.HasDegree b D R I f.cell c) ∧
          (i.EvenAssociators a D r I f.cell →
            j.EvenAssociators b D R I f.cell ∧ j.EndpointSupport b D R I f.cell ∧
            j.four b D R I = i.four a D r I) ∧
          (i.Valid a D r I f.cell → j.Valid b D R I f.cell) := by
  obtain ⟨p⟩ := Packing.exists_packing he ha.1 hr f.cell
  let u := a.retained D r a.boundary
  have x : u.Agrees D R f s := ha.retained p.le
  have y : u.BoundaryValid D R f s := hb.retained hd p.le
  have ec : u.cut = a.cut.retain D r := rfl
  refine ⟨p,p.agrees ec x hf,p.boundary ec x y hd,fun g k ↦ ?_,fun I hi i fi ↦ ?_⟩
  · exact (p.omega ec x g k).trans (congrArg (act p.w) (retained_omega p.le g k))
  · obtain ⟨m,cm,fm,_,z,em,om,eq,_,v⟩ :=
      IntervalChoice.automatic_support hd p.width hi ha hb fi hi.midpoint.1 hi.midpoint.2
    refine ⟨m.recode p.w,p.factors ec y fm,cm,om,?_,?_,?_,?_⟩
    · intro g k
      rw [p.interval ec y,← eq]
    · intro c q
      exact p.degree ec x y fm he hd hi (q.retain he hd p.width hi ha hb fi eq)
    · intro w
      exact ⟨p.even ec y fm (em w),p.endpoints ec x y fm (em w) z,
        (p.four ec x y fm (em w) hd hi).trans v⟩
    · intro w
      refine p.valid_choice ec x y hd hi ⟨fm,em w.2.1,z,?_⟩
      intro g h k l
      rw [v,om]
      exact w.2.2.2 g h k l

end Onsiteability
