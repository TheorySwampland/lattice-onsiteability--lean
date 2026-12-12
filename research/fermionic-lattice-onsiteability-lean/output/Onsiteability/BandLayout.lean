import Onsiteability.ReverseTest

/-!
# Geometric data for one block boundary

All fields describe regions or sites. Validity uses the actual finite
window tests and the same original unitary for every boundary.
-/

noncomputable section
namespace Onsiteability.Cut

structure BandLayout where
  /-- Measured windows in the original ring. -/
  K : Region
  J : Region
  /-- Common band, left and right halves. -/
  I : Region
  V : Region
  W : Region
  /-- The two original inputs and corresponding remote output flanks. -/
  L : Region
  R : Region
  O : Region
  P : Region
  /-- Extra left and right registers. -/
  A : Region
  B : Region
  /-- Gate sites in the enlarged net. -/
  carrier : Block

namespace BandLayout

variable (d : BandLayout)

def full := d.I ⊔ d.A ⊔ d.B
def left (u : U) := edge u d.L d.I d.O ⊔ localAlg d.A
def right (u : U) := edge u d.R d.I d.P ⊔ localAlg d.B

structure Valid (u : U) (S : Region) (n : Site → Region) (arena : Set Site) (L r : ℕ) : Prop where
  from_left : Window u S d.K d.J d.I d.W d.L d.R d.O d.P
  from_right : Window u S d.J d.K d.I d.V d.R d.L d.P d.O
  split : d.I = d.V ⊔ d.W
  halves : Disjoint d.V d.W
  one : IndexOneAt S d.K d.J u
  fresh : Disjoint S (d.A ⊔ d.B)
  ab : Disjoint d.A d.B
  a : d.A.1.Nonempty
  b : d.B.1.Nonempty
  placed : d.full ≤ d.carrier.sup n
  nonempty : d.carrier.Nonempty
  inside : (d.carrier : Set Site) ⊆ arena
  diameter : Small L r d.carrier

def Aligned (u w : U) : Prop :=
  image w (d.left u) = localAlg (d.V ⊔ d.A) ∧ image w (d.right u) = localAlg (d.W ⊔ d.B)

theorem left_le (u : U) : d.left u ≤ localAlg d.full :=
  (join_le (edge_le ..) d.A).trans (localAlg_mono le_sup_left)

theorem right_le (u : U) : d.right u ≤ localAlg d.full :=
  join_le ((edge_le u d.R d.I d.P).trans (localAlg_mono le_sup_left)) d.B

variable {u v w : U} {d} {S : Region} {n : Site → Region} {arena : Set Site} {L r : ℕ}

theorem Valid.choose (h : d.Valid u S n arena L r) (hu : u.val ∈ localAlg S) :
    ∃ w, LocalEven d.full w ∧ d.Aligned u w ∧ Gate.Valid ⟨d.carrier,w⟩ n arena L r := by
  have i := h.from_left.2.1
  have ia := h.fresh.mono i (show d.A ≤ d.A ⊔ d.B from le_sup_left)
  have ib := disjoint_sup_left.mpr ⟨h.fresh.mono i le_sup_right,h.ab⟩
  obtain ⟨w,hw,hl,hr⟩ := direct_gate hu h.from_left h.from_right h.split h.halves h.one ia ib h.a h.b
  exact ⟨w,hw,⟨hl,hr⟩,h.nonempty,h.inside,h.diameter,hw.mono h.placed⟩

theorem Aligned.before (a : d.Aligned u w) (f : ∀ X ∈ localAlg d.full, conjugate v X = X) :
    d.Aligned u (w*v) := by
  rw [Aligned,image_mul,image_mul,image_fixed (C := d.left u) (fun X hx ↦ f X (d.left_le u hx)),
    image_fixed (C := d.right u) (fun X hx ↦ f X (d.right_le u hx))]
  exact a

theorem Aligned.after (a : d.Aligned u w) (h : d.Valid u S n arena L r)
    (f : ∀ X ∈ localAlg d.full, conjugate v X = X) : d.Aligned u (v*w) := by
  have l : d.V ⊔ d.A ≤ d.full :=
    (sup_le_sup_right (le_sup_left.trans h.split.ge) d.A).trans le_sup_left
  have b : d.W ⊔ d.B ≤ d.full :=
    sup_le_sup_right ((le_sup_right.trans h.split.ge).trans le_sup_left) d.B
  rw [Aligned,image_mul,image_mul,a.1,a.2]
  exact ⟨image_fixed fun X hx ↦ f X (localAlg_mono l hx),
    image_fixed fun X hx ↦ f X (localAlg_mono b hx)⟩

end BandLayout
end Onsiteability.Cut
