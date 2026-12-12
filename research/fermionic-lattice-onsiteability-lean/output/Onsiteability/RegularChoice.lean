import Onsiteability.AttachedLaw

/-!
# A single enlarged disk with all old and all path-adjusted intervals

The disk action and its circuits are chosen before the arcs. Endpoint
modes, the path schedules and the test three-cochain may then depend on
the arc. Only the final four-operator test is left to a cochain equality.
-/

noncomputable section
namespace Onsiteability.OddEndpoint
open RegularNet

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  (s : Section e) {V : G →* U} {χ : B → B → Bit}
  {F : Family G} {D : Disk} {r : ℕ} {I : Arc} {a : Restriction B}
  {i : IntervalChoice B} {A : Finset Site}

/-- What is obtained on one path. All comparisons are to the old interval
on the original disk, not to a freely chosen operator with the same index. -/
def Adjusted (a a' : Restriction B) (D : Disk) (r : ℕ) (I : Arc) (c : Cell)
    (i j : IntervalChoice B) (χ : B → B → Bit) (P : SlotPath a.cut D r I A i.split)
    (b : B → B → B → Phase) : Prop :=
  j.split = i.split ∧ j.cochain = b ∧
  j.Factors a' D r I c ∧ j.EvenAssociators a' D r I c ∧ j.EndpointSupport a' D r I c ∧
  (∀ g h, j.interval a' D r I g h =
    i.interval a D r I g h * cord χ (mode 1 P.i) (mode 1 P.k) g h) ∧
  (∀ g h, j.leftPart g h = i.leftPart g h * cord χ (mode 1 P.i) (mode 1 P.j) g h) ∧
  (∀ g h k l, j.four a' D r I g h k l =
    i.four a D r I g h k l * phase (correction s χ g h k l)) ∧
  (j.Valid a' D r I c ↔ ∀ g h k l,
    i.four a D r I g h k l * phase (correction s χ g h k l) = phase (d3 b g h k l))

theorem adjust (he : Central e) (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hs : A ⊆ a.cut.belt D r) (p : Collar a.cut D r F.cell)
    (hp : p.add = partialNet B A) (hv : Onsite e (a.cut.inside.sup p.add) V)
    (ht : ∀ u ∈ A, SpinTwist V (mode 1 u) (label B 1 u))
    (hf : i.Factors a D r I F.cell) (hg : i.EvenAssociators a D r I F.cell)
    (hd : i.EndpointSupport a D r I F.cell) (hr : Room i r)
    (P : SlotPath a.cut D r I A i.split) (hχ : Closed χ) (b : B → B → B → Phase) :
    ∃ j, Adjusted s a (a.enlarged s p V) D r I F.cell i j χ P b := by
  obtain ⟨l,q,hf',hl,_⟩ := attached_factors s V χ p P hb hf hs hp hr b
  have hx := ht _ P.start.1
  have hm := ht _ P.last.start.1
  have hy := ht _ P.finish.1
  have hz : label B 1 P.i ≠ label B 1 P.k := fun h ↦ P.ik (congrArg Prod.fst h)
  have hne {u v : Site} (h : u ≠ v) : mode 1 u ≠ mode 1 v :=
    fun h' ↦ h (congrArg Prod.fst h')
  have ix (u : Site) (hu : u ∈ A) : mode 1 u ∈ (a.cut.inside.sup p.add).1 :=
    (SlotPath.all_le hp hs hu).1 (by simp [slot])
  have iz : label B 1 P.i ∈ (a.cut.inside.sup p.add).2 :=
    (SlotPath.all_le hp hs P.start.1).2 (by simp [slot])
  have ez := (SlotPath.end_le hp hs P.start.1 P.start.2).2
    (show label B 1 P.i ∈ (slot B 1 P.i).2 by simp [slot])
  have ew := (SlotPath.end_le hp hs P.finish.1 P.finish.2).2
    (show label B 1 P.k ∈ (slot B 1 P.k).2 by simp [slot])
  obtain ⟨hg',hd',hν⟩ := attached_law s p q b he ha hb hf hg hd hχ hv hx hm hy hz
    (hne P.ik) (hne P.ij) (hne P.jk.symm) (ix _ P.start.1) (ix _ P.last.start.1)
    (ix _ P.finish.1) iz ez ew hl
  refine ⟨attach s V χ i (mode 1 P.i) (mode 1 P.k) l q b,rfl,rfl,hf',hg',hd',
    attached_interval s V χ l q b p hb hf (ix _ P.start.1)
    (ix _ P.finish.1),attached_left s V χ l q b hl,hν,?_⟩
  constructor
  · intro h g v k u
    rw [← hν]
    exact h.2.2.2 g v k u
  · intro h
    exact ⟨hf',hg',hd',fun g v k u ↦ (hν g v k u).trans (h g v k u)⟩

/-- Same enlarged disk for every interval and every binary cocycle.
This includes old choices without a path or spare circuit depth. -/
theorem regular_choice [Finite B] (he : Central e) (ha : a.Agrees D r F s)
    (hb : a.BoundaryValid D r F s) (hs : A ⊆ a.cut.belt D r)
    (hu : ∀ u ∈ A, a.cut.pad u = none) (hr : 2 * Nat.card B ≤ r) :
    ∃ a' : Restriction B, a'.cut.inside = a.cut.inside ∧ a'.boundary = a.boundary ∧
      (∀ g h, a'.omegaBoundary D r F s g h = a.omegaBoundary D r F s g h) ∧
      a'.Agrees D r F s ∧ a'.BoundaryValid D r F s ∧
      (∀ I i, IntervalChoice.Valid i a D r I F.cell → i.Valid a' D r I F.cell) ∧
      ∀ I i, IntervalChoice.Factors i a D r I F.cell → i.EvenAssociators a D r I F.cell →
        i.EndpointSupport a D r I F.cell → Room i r →
        ∀ (P : SlotPath a.cut D r I A i.split) (χ : B → B → Bit), Closed χ →
        ∀ b, ∃ j, Adjusted s a a' D r I F.cell i j χ P b := by
  obtain ⟨p,V,hp,hv,hq,ht⟩ := action s he F.cell ha.1 hs hu hr
  exact ⟨a.enlarged s p V,rfl,rfl,a.enlarged_omega s p V ha hv,
    a.enlarged_agrees s p V ha hv hq,a.enlarged_boundary s p V ha hb hv,
    fun _ _ h ↦ IntervalChoice.enlarged_valid s p V ha hv h,
    fun _ _ hf hg hd hroom P _ hχ ↦ adjust s he ha hb hs p hp hv ht hf hg hd hroom P hχ⟩

end Onsiteability.OddEndpoint
