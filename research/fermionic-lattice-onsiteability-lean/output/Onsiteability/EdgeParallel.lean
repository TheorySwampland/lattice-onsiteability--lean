import Onsiteability.EdgeSeparation

/-!
# Four physical layers for the full second control at fixed labels

Only the gate selection depends on the two incident labels. The same
physical arenas work simultaneously for all label configurations.
-/

noncomputable section
namespace Onsiteability.Face
open scoped Classical

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {N n D b J : ℕ} {c : Cell} {A T : G →* U} {Y : Grid N → G → U}
  {P : Grid N → G →* U} {E : Side → Grid N → B → B → Circuit}

def select (E : Side → Grid N → B → B → Circuit) (z : Grid N → B) (l : Bond N) :=
  E l.1 l.2 (z l.2) (z (l.1.next l.2))

def second (E : Side → Grid N → B → B → Circuit) (z : Grid N → B) :=
  Parallel.over (bonds N) (fun l ↦ value (select E z l))

def edgeRange (b J : ℕ) := gateBound b J * gateBound b J

theorem margin_le_loss (b J : ℕ) : edgeMargin b J ≤ edgeLoss b J :=
  Nat.le_add_right ..

theorem loss_le_size (r b J : ℕ) : edgeLoss b J ≤ edgeSize r b J := by
  unfold edgeSize edgeLoss
  omega

namespace OpenGates
variable (H : OpenGates s c D n b J A T Y P E) (pn : 0 < n) (room : edgeMargin b J ≤ n)
include H pn room

theorem parallel (z : Grid N → B) :
    ∃ C : Circuit, C.length = 4 ∧
      ValidCircuit (balanced c D B) (strip n N b) (2*n*N) (gateBound b J) C ∧
      value C = second E z := by
  have h : b ≤ edgeMargin b J := Nat.le_add_right ..
  let S := arena n b (edgeMargin b J) (N := N)
  have sep (i) (_ : i ∈ bonds N) (l) (_ : l ∈ bonds N) (ne : i ≠ l) :
      Disjoint (S i) (S l) := arena_disjoint pn h room ne
  have ob (l) (_ : l ∈ bonds N) : ∃ C : Circuit, C.length = 4 ∧
      ValidCircuit (balanced c D B) (S l) (2*n*N) (gateBound b J) C ∧
      value C = value (select E z l) :=
    ⟨_,(H _ _ _ _).1,(H _ _ _ _).2.1,rfl⟩
  obtain ⟨C,len,v,eq⟩ := Parallel.circuit (balanced_geo _ _ _).separated (gate_ge b J) sep ob
  refine ⟨C,len,v.enlarge (Finset.coe_subset.mpr ?_),eq⟩
  intro x hx
  obtain ⟨l,_,t⟩ := Finset.mem_biUnion.mp hx
  exact arena_strip h room l t

theorem physical (p : 0 < N) (z : Grid N → B) :
    LocalEven ((strip n N b).sup (balanced c D B)) (second E z) ∧
    Mobile (balanced c D B) (torus (2*n*N)) (2*n*N) (edgeRange b J) (second E z) := by
  obtain ⟨C,_,v,eq⟩ := H.parallel pn room z
  rw [← eq]
  exact ⟨v.local_value,(v.enlarge (Finset.coe_subset.mpr (strip_sub pn p b))).mobile
    (balanced_geo _ _ _).separated⟩

theorem at_middle (z : Grid N → B) (d : Side) (i : Grid N) :
    Cut.AgreesOn (second E z) (edge s A T Y P i (d.next i) (z i) (z (d.next i)))
      ((d.middle n b (edgeLoss b J) i).sup (balanced c D B)) := by
  have h : b ≤ edgeMargin b J := Nat.le_add_right ..
  let R := fun l : Bond N ↦ (arena n b (edgeMargin b J) l).sup (balanced c D B)
  have sep (l) (_ : l ∈ bonds N) (j) (_ : j ∈ bonds N) (ne : l ≠ j) : Disjoint (R l) (R j) :=
    Prod.disjoint_iff.mpr ((balanced_geo c D B).separated.on_sets (arena_disjoint pn h room ne))
  have a (l) (_ : l ∈ bonds N) : LocalEven (R l) (value (select E z l)) :=
    (H _ _ _ _).2.1.local_value
  have k := Parallel.on_one sep a (mem_bonds (d,i))
  have t : (d.middle n b (edgeLoss b J) i).sup (balanced c D B) ≤ R (d,i) :=
    Finset.sup_mono (Side.middle_mono (margin_le_loss b J))
  intro X hx
  exact (k _ (localAlg_mono t hx)).trans ((H d i _ _).2.2 X hx)

end OpenGates
end Onsiteability.Face
