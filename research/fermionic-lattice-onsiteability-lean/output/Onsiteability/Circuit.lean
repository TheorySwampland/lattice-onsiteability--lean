import Onsiteability.Net
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Periodic sites, gates and finite circuits

Atlas 96, "Exact lattice action" and "Allowed stabilization and conclusion".
A positive side length uses a centered fundamental domain. Side zero is reserved
for the unwrapped plane. All diameter tests use the lattice maximum metric.
Operator multiplication in a list is from left to right, so the rightmost gate
acts first. The entries of a layer have disjoint supports.
-/

noncomputable section
namespace Onsiteability

/-- A local Fock factor and a bosonic factor of dimension `levels + 1`. -/
structure Device where
  /-- Number of complex fermion modes. Zero is allowed. -/
  modes : ℕ
  /-- Bosonic dimension minus one. -/
  levels : ℕ
  deriving DecidableEq

/-- Hilbert dimension of a local factor. -/
def Device.dim (d : Device) : ℕ := 2 ^ d.modes * (d.levels + 1)

/-- Concrete registers for a given site and tag. Tag zero is the original system. -/
def Device.region (d : Device) (x : Site) (tag : ℕ) : Region :=
  ((Finset.range d.modes).image (fun i ↦ (x, tag, i)), {(x, tag, d.levels)})

/-- Integer lattice translation by a multiple of a period. -/
def shift (q : ℕ) (z : Site) : Site := ((q : ℤ) * z.1, (q : ℤ) * z.2)

/-- A square unit cell extended periodically to the whole plane. -/
structure Cell where
  /-- The side length of the input period. -/
  q : ℕ
  /-- The period is nonzero. -/
  positive : 0 < q
  /-- The physical factors at a site. -/
  device : Site → Device
  /-- One fixed periodic rule for the site dimensions. -/
  periodic : ∀ x z, device (x + shift q z) = device x

/-- Physical local net, including the purely bosonic case. -/
def Cell.net (c : Cell) (x : Site) : Region := (c.device x).region x 0

/-- Centered representatives of the integers modulo `L`. -/
def segment (L : ℕ) : Finset ℤ :=
  Finset.Ico (-((L : ℤ) / 2)) ((L : ℤ) - (L : ℤ) / 2)

/-- One square torus, as representatives in the plane. -/
def torus (L : ℕ) : Finset Site := segment L ×ˢ segment L

/-- Periodic identification of one coordinate, with no phase. -/
def wrapCoord (L : ℕ) (i : ℤ) : ℤ :=
  (i + (L : ℤ) / 2) % (L : ℤ) - (L : ℤ) / 2

/-- Quotient to the torus, or identity on the plane at `L = 0`. -/
def wrap (L : ℕ) (x : Site) : Site := (wrapCoord L x.1, wrapCoord L x.2)

/-- The maximum metric in lattice units. -/
def close (r : ℕ) (x y : Site) : Prop :=
  (x.1 - y.1).natAbs ≤ r ∧ (x.2 - y.2).natAbs ≤ r

/-- Distance at most `r` allowing periodic lifts. -/
def Near (L r : ℕ) (x y : Site) : Prop := ∃ z : Site, close r x (y + shift L z)

/-- Diameter test used for gates and blocks. -/
def Small (L r : ℕ) (S : Finset Site) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, Near L r x y

/-- A gate with a declared geometric support. -/
structure Gate where
  /-- Sites acted upon. -/
  support : Finset Site
  /-- The exact unitary, including its scalar phase. -/
  op : U

/-- Multiplication order within a disjoint layer is immaterial. -/
abbrev Layer : Type := List Gate

/-- A finite sequence of layers. -/
abbrev Circuit : Type := List Layer

/-- Ordered product of one layer. -/
def layerValue (l : Layer) : U := (l.map Gate.op).prod

/-- Exact value of the circuit. -/
def value (C : Circuit) : U := (C.map layerValue).prod

/-- Locality, containment and grading of a gate. -/
def Gate.Valid (g : Gate) (net : Site → Region) (arena : Set Site) (L r : ℕ) : Prop :=
  g.support.Nonempty ∧ (g.support : Set Site) ⊆ arena ∧ Small L r g.support ∧
    LocalEven (g.support.sup net) g.op

/-- An admissible layer has no two gates touching the same site. -/
def ValidLayer (net : Site → Region) (arena : Set Site) (L r : ℕ) (l : Layer) : Prop :=
  l.Pairwise (fun g h ↦ Disjoint g.support h.support) ∧
    ∀ g ∈ l, g.Valid net arena L r

/-- Depth and range are bounded by the same uniform number. -/
def ValidCircuit (net : Site → Region) (arena : Set Site) (L r : ℕ) (C : Circuit) : Prop :=
  C.length ≤ r ∧ ∀ l ∈ C, ValidLayer net arena L r l

/-- Existence of an even finite-depth realization on the specified sites. -/
def Implemented (net : Site → Region) (arena : Set Site) (L r : ℕ) (u : U) : Prop :=
  ∃ C : Circuit, ValidCircuit net arena L r C ∧ value C = u

/-- Circuit truncation by retaining gates entirely in a region. -/
def cutoff (D : Finset Site) (C : Circuit) : Circuit :=
  C.map (fun l ↦ l.filter (fun g ↦ decide (g.support ⊆ D)))

@[simp] theorem wrapCoord_zero (i : ℤ) : wrapCoord 0 i = i := by simp [wrapCoord]

@[simp] theorem wrap_zero (x : Site) : wrap 0 x = x := by simp [wrap]

theorem wrapCoord_of_mem {L : ℕ} {i : ℤ} (hi : i ∈ segment L) : wrapCoord L i = i := by
  rw [segment, Finset.mem_Ico] at hi
  rw [wrapCoord, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem wrap_of_mem {L : ℕ} {x : Site} (hx : x ∈ torus L) : wrap L x = x := by
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hx
  exact Prod.ext (wrapCoord_of_mem ha) (wrapCoord_of_mem hb)

theorem Implemented.one (net : Site → Region) (arena : Set Site) (L r : ℕ) :
    Implemented net arena L r 1 :=
  ⟨[], ⟨Nat.zero_le _, fun _ h ↦ False.elim (List.not_mem_nil h)⟩, rfl⟩

theorem cutoff_valid {net : Site → Region} {S : Set Site} {L r : ℕ} {C : Circuit}
    (h : ValidCircuit net S L r C) (D : Finset Site) :
    ValidCircuit net (D : Set Site) L r (cutoff D C) := by
  refine ⟨by simpa [cutoff] using h.1, ?_⟩
  intro l hl
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hl
  obtain ⟨hd, hv⟩ := h.2 k hk
  refine ⟨hd.filter _, ?_⟩
  intro g hg
  obtain ⟨hmem, hD⟩ := List.mem_filter.mp hg
  have hs : g.support ⊆ D := of_decide_eq_true hD
  exact ⟨(hv _ hmem).1, Finset.coe_subset.mpr hs, (hv _ hmem).2.2⟩

end Onsiteability
