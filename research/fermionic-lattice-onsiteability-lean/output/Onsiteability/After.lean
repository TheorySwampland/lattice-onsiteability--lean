import Onsiteability.Collar
import Onsiteability.Definition

/-!
# Ordinary extension after computing the physical defect

This is the full-grading late convention of the 1144556c supplement. The
new onsite action is part of the interval calculus, while the original
index is tested on the original net. The alternative spectator convention
is kept separately in Late.lean.

With allowBoson = false there are no devices at the initial step. With
allowBoson = true a device containing no fermion may already be present.
All extensions here are literal inclusions of the old named registers.
-/

noncomputable section
namespace Onsiteability.After

variable {G B : Type} [Group G] [Group B] {e : Extension G B}

/-- Initial resources. In either case the physical disk has all its own
fermions, and every extra complex mode waits until after the index test. -/
def Available (allowBoson : Bool) (d : Cut) : Prop :=
  ∀ i t, d.pad i = some t → allowBoson = true ∧ t.modes = 0

/-- No circuit for this defect is assumed on the smaller net. -/
def Initial (a : Restriction B) (D : Disk) (r : ℕ) (F : Family G) (s : Section e) : Prop :=
  ∀ g h, LocalEven ((a.cut.belt D r).sup (a.cut.net D r F.cell))
      (a.omegaBoundary D r F s g h) ∧
    a.cut.IndexOne D r F.cell (a.omegaBoundary D r F s g h)

/-- Extend the old lifts by the section of a product of onsite actions.
The boundary representatives remain those of the physical defect. -/
def extended (s : Section e) (a : Restriction B) {D : Disk} {r : ℕ} {c : Cell}
    (p : Collar a.cut D r c) (v : Site → G →* U) : Restriction B :=
  ⟨p.result,fun g ↦ a.disk g * onsiteProduct a.cut.inside.toList v (lift s g),a.boundary⟩

/-- The same old physical defect is now represented by an actual circuit.
All subsequent conjugations use the extended disk, even for mixed gates. -/
def Test (s : Section e) (F : Family G) (D : Disk) (r : ℕ) (a : Restriction B)
    (p : Collar a.cut D r F.cell) (v : Site → G →* U) : Prop :=
  (∀ x ∈ a.cut.inside, Onsite e (p.add x) (v x)) ∧
  (∀ g h, ValidCircuit (p.result.net D r F.cell) (p.result.belt D r : Set Site)
    0 r (a.boundary g h) ∧ value (a.boundary g h) = a.omegaBoundary D r F s g h) ∧
  ∀ I : Arc, D.Long r I → ∃ i : IntervalChoice B, i.Valid (extended s a p v) D r I F.cell

/-- The original disk precedes the full-index test. The additional
representation precedes all choices on arcs of that disk. -/
def Vanishing (allowBoson : Bool) (s : Section e) (F : Family G) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∀ D : Disk, D.Large r → ∃ a : Restriction B,
    Available allowBoson a.cut ∧ a.Agrees D r F s ∧ Initial a D r F s ∧
    ∃ (p : Collar a.cut D r F.cell) (v : Site → G →* U), Test s F D r a p v

/-- Candidate with exactly the original stable onsite conclusion. -/
def Claim (allowBoson : Bool) : Prop :=
  ∀ (G B : Type) [Group G] [Group B] [Finite G] [Finite B]
    (e : Extension G B) (_ : Central e) (s : Section e) (F : Family G),
      Admissible e F → (Vanishing allowBoson s F ↔ StablyOnsite e F)

variable {allow : Bool} {d : Cut} {D : Disk} {r : ℕ} {s : Section e} {F : Family G}
  {a : Restriction B} {p : Collar a.cut D r F.cell} {v : Site → G →* U}

theorem Available.no_extra (hd : Available false d) (i : Site) : d.pad i = none := by
  cases h : d.pad i with
  | none => rfl
  | some t => cases (hd i t h).1

theorem Available.modes (hd : Available allow d) (D : Disk) (r : ℕ) (c : Cell) (i : Site) :
    (d.net D r c i).1 = (c.net i).1 := by
  unfold Cut.net
  split
  · cases h : d.pad i with
    | none => simp
    | some t => simp [Device.region,(hd i t h).2]
  · simp

theorem Available.full_parity (hd : Available allow d) (D : Disk) (r : ℕ) (c : Cell) :
    d.P D r c = regionParity (d.inside.sup c.net) := by
  have hm (S : Finset Site) : (S.sup (d.net D r c)).1 = (S.sup c.net).1 := by
    induction S using Finset.induction_on with
    | empty => rfl
    | @insert i S _ ih => simp [Finset.sup_insert,hd.modes D r c,ih]
  unfold Cut.P regionParity
  rw [hm]

theorem Test.col (ht : Test s F D r a p v) (ha : a.Agrees D r F s)
    (hi : Initial a D r F s) :
    (extended s a p v).Agrees D r F s ∧ (extended s a p v).BoundaryValid D r F s ∧
      ∀ g h, (extended s a p v).omegaBoundary D r F s g h = a.omegaBoundary D r F s g h := by
  obtain ⟨V,hv,hp,hq⟩ := onsite_product_disk p.geometric ht.1 r
  have h : extended s a p v = a.enlarged s p V := by
    unfold extended Restriction.enlarged padLift
    simp only [hp]
  rw [h]
  refine ⟨a.enlarged_agrees s p V ha hv hq,fun g k ↦ ?_,a.enlarged_omega s p V ha hv⟩
  rw [a.enlarged_omega s p V ha hv]
  exact ⟨(p.index (hi g k).1).mpr (hi g k).2,ht.2.1 g k⟩

theorem Vanishing.col (h : Vanishing allow s F) : Onsiteability.Vanishing s F := by
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r,hr,fun D hD ↦ ?_⟩
  obtain ⟨a,_,ha,hi,p,v,ht⟩ := h D hD
  obtain ⟨h₁,h₂,_⟩ := ht.col ha hi
  exact ⟨_,h₁,h₂,ht.2.2⟩

theorem Vanishing.allow_boson (h : Vanishing false s F) : Vanishing true s F := by
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r,hr,fun D hD ↦ ?_⟩
  obtain ⟨a,ha,ht⟩ := h D hD
  exact ⟨a,fun i t h ↦ ⟨rfl,(ha i t h).2⟩,ht⟩

end Onsiteability.After
