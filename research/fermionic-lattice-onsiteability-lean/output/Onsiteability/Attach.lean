import Onsiteability.SlotPath
import Onsiteability.OddCocycle
import Onsiteability.IntervalTensor

/-!
# Attaching odd endpoint operators to an existing interval

The new Majoranas are inserted next to each other, between the old
adjustments. Moving their even product through the old right adjustment
costs no sign even if that adjustment is odd. No choice of cutoff changes.
-/

noncomputable section
namespace Onsiteability

theorem EndpointPair.insert_modes {L R : Region} {a b : U} (h : EndpointPair L R a b)
    {x y : Address} (hx : x ∈ L.1) (hy : y ∈ R.1) (t : Bit) :
    EndpointPair L R (a * parityPower (majorana x) t) (parityPower (majorana y) t * b) := by
  rcases bit_cases t with rfl | rfl
  · simpa using h
  rw [parityPower_odd,parityPower_odd]
  refine ⟨mul_mem h.1 (majorana_mem hx),mul_mem (majorana_mem hy) h.2.1,?_⟩
  have ox := majorana_odd x
  have oy := majorana_odd y
  rcases h.2.2 with ⟨ha,hb⟩ | ⟨ha,hb⟩
  · right
    change grade (a.val * (majorana x).val) = -(a.val * (majorana x).val) ∧
      grade ((majorana y).val * b.val) = -((majorana y).val * b.val)
    unfold IsEven at ha hb
    unfold IsOdd at ox oy
    rw [map_mul,map_mul,ha,hb,ox,oy,mul_neg,neg_mul]
    exact ⟨rfl,rfl⟩
  · left
    change grade (a.val * (majorana x).val) = a.val * (majorana x).val ∧
      grade ((majorana y).val * b.val) = (majorana y).val * b.val
    unfold IsOdd at ha hb ox oy
    rw [map_mul,map_mul,ha,hb,ox,oy,neg_mul_neg,neg_mul_neg]
    exact ⟨rfl,rfl⟩

theorem LocalEven.commutes_unit {R S : Region} {u v : U} (hu : LocalEven R u)
    (hd : Disjoint R S) (hv : v.val ∈ localAlg S) : Commute u v :=
  Subtype.ext (commute_external (Prod.disjoint_iff.mp hd) hu.1 hu.2 hv).eq

namespace OddEndpoint
open RegularNet

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  (s : Section e) (V : G →* U) (χ : B → B → Bit)
  {F : Family G} {D : Disk} {r : ℕ} {I : Arc} {a : Restriction B}
  (i : IntervalChoice B) (x y : Address) (l q : B → B → Circuit)
  (b : B → B → B → Phase)

/-- A single new choice, with its own recomputed discrepancies and phase. -/
def attach : IntervalChoice B where
  adjustL g h := i.adjustL g h * parityPower (majorana x) (χ g h)
  adjustR g h := parityPower (majorana y) (χ g h) * i.adjustR g h
  split := i.split
  first g h := i.first g h ++ l g h
  last g h := i.last g h ++ q g h
  gammaL g h k := i.gammaL g h k * left s V χ x g h k
  gammaR g h k := i.gammaR g h k * right s V χ y g h k
  cochain := b

theorem inserted {R S : Region} (hd : Disjoint R S) {u v w : U}
    (hv : v.val ∈ localAlg R) (hw : LocalEven R w)
    (hx : x ∈ S.1) (hy : y ∈ S.1) (t : Bit) :
    u * parityPower (majorana x) t * (parityPower (majorana y) t * v) * w =
      u * v * w * parityPower (pairGate x y) t := by
  have hp := power_local (pair_local hx hy) t
  rw [← mul_assoc _ (parityPower (majorana y) t),mul_assoc u _ (parityPower (majorana y) t),
    ← power_pair,show majorana x * majorana y = pairGate x y from rfl,mul_assoc u _ v,
    (hp.commutes_unit hd.symm hv).eq,← mul_assoc,mul_assoc _ (parityPower _ t) w,
    (hp.commute hw (Prod.disjoint_iff.mp hd.symm)).eq,mul_assoc (u*v) w]

variable {i x y} (p : Collar a.cut D r F.cell)

theorem attached_interval (hb : a.BoundaryValid D r F s) (hi : i.Factors a D r I F.cell)
    (hx : x ∈ (a.cut.inside.sup p.add).1) (hy : y ∈ (a.cut.inside.sup p.add).1) (g h : B) :
    (attach s V χ i x y l q b).interval (a.enlarged s p V) D r I g h =
      i.interval a D r I g h * cord χ x y g h := by
  have hm := (hi.2.2 g h).1.2.1
  have hw := (cutoff_valid (hb g h).2.1 (a.cut.strip D r I.start I.length)).local_value
  exact inserted x y p.disjoint (localAlg_mono (Finset.sup_mono Finset.inter_subset_left) hm)
    (hw.mono (Finset.sup_mono Finset.inter_subset_left)) hx hy (χ g h)

theorem attached_left {m : Address} (hl : ∀ g h, value (l g h) = cord χ x m g h) (g h : B) :
    (attach s V χ i x y l q b).leftPart g h = i.leftPart g h * cord χ x m g h := by
  change value (i.first g h ++ l g h) = _
  rw [value_append,hl]
  rfl

/-- The old half schedules leave two layers of room within the same bound. -/
def Room (i : IntervalChoice B) (r : ℕ) : Prop :=
  ∀ g h, (i.first g h).length + 2 ≤ r ∧ (i.last g h).length + 2 ≤ r

end OddEndpoint
end Onsiteability
