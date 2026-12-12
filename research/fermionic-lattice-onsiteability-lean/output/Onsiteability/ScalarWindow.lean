import Onsiteability.SectorSchedule

/-! # A single finite dependence radius before the disk and its volume are chosen -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {B L I : Type} [Group B] [MulAction B L] [Fintype I]
  {R : Region} {p : Resolution R I} {x : I → Config L} {M : Finset Point}
  {net : Site → Region} {S : Finset Site} {d m k q r : ℕ}
open Interaction
variable {a b : B → B → Density.Rule L Angle}
  {c : B → B → B → Density.Rule L Angle} {v : B → Density.Rule L Angle}

def ScalarRange (d k : ℕ) (v : B → Density.Rule L Angle)
    (a b : B → B → Density.Rule L Angle) (c : B → B → B → Density.Rule L Angle) :=
  (∀ g, Depends k (bulkRule d v g)) ∧ (∀ g h, Depends k (a g h)) ∧
    (∀ g h, Depends k (b g h)) ∧ ∀ g h t, Depends k (c g h t)

theorem common_range {A T : Type} [AddCommGroup A] [Fintype T] (w : T → Density.Rule L A) :
    ∃ k, ∀ i, Depends k (w i) := by
  choose r h using fun i ↦ bounded_support (w i)
  exact ⟨Finset.univ.sup r,fun i y z p ↦ h i y z fun j hj ↦ p j
    (box_mono (Finset.le_sup (f := r) (Finset.mem_univ i)) hj)⟩

omit [Group B] [MulAction B L] in
theorem scalar_range [Fintype B] (d : ℕ) (v : B → Density.Rule L Angle)
    (a b : B → B → Density.Rule L Angle) (c : B → B → B → Density.Rule L Angle) :
    ∃ k, ScalarRange d k v a b c := by
  let w : B ⊕ (B × B) ⊕ (B × B) ⊕ (B × B × B) → Density.Rule L Angle :=
    Sum.elim (bulkRule d v) (Sum.elim (Function.uncurry a)
      (Sum.elim (Function.uncurry b) (fun t ↦ c t.1 t.2.1 t.2.2)))
  obtain ⟨k,h⟩ := common_range w
  exact ⟨k,fun i ↦ h (.inl i),fun i j ↦ h (.inr (.inl (i,j))),
    fun i j ↦ h (.inr (.inr (.inl (i,j)))),
    fun i j l ↦ h (.inr (.inr (.inr (i,j,l))))⟩

def ReadsInside (p : Resolution R I) (x : I → Config L) (net : Site → Region)
    (S : Finset Site) (q r : ℕ) :=
  ∀ z, window 0 r (shift q z) ⊆ S → Reads p x net q r z

theorem ReadsInside.around {z : Point} (a : ReadsInside p x net S q r)
    (h : FitsAnchor S q r k z) : ReadsAround p x net q r k z := by
  intro i hi
  apply a
  rw [shift_add]
  exact (window_enlarge hi 0 q (shift q z)).trans h

def RimFits (S : Finset Site) (M : Finset Point) (J : Mask) (q d r k : ℕ) :=
  ∀ i ∈ [ex,ey], ∀ z, crossing M i z → J z = true → FitsAnchor S q r k (shift d z)

theorem ReadsInside.rim {T : Finset Site} {J : Mask} (a : ReadsInside p x net S q r)
    (h : RimFits T M J q d r k) (sub : T ⊆ S) :
    ∀ i ∈ [ex,ey], EdgeFits p x net T M J q d r k i := by
  intro i hi z hz t
  have m := h i hi z hz t
  exact ⟨a.around (k := k) (Finset.Subset.trans m sub),m⟩

end Onsiteability.Plaquette
