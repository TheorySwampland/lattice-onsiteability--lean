import Onsiteability.DevicePack
import Onsiteability.Necessity
import Onsiteability.RecodeLabel

/-!
# The two register presentations of a fixed blocking

The intermediate presentation has one separate label per anchor. The
final presentation has a single device as required by Blocking. Both
use identical fermion addresses, so all odd operators remain literal.
-/

noncomputable section
namespace Onsiteability.Pack

variable {N : ℕ} (b : Blocking N) (m d : ℕ) (c : Cell)

def extra (x : Site) := add (b.extra x) m d x

def rawAux (x : Site) := b.auxiliary x ⊔ extra b m d x

def rawBlock (x : Site) := b.enlarged c x ⊔ extra b m d x

def rawNet (x : Site) := b.net c x ⊔ if x ∈ b.anchor then extra b m d x else ⊥

def packed : Blocking N := { b with extra := fun x ↦ bigger (b.extra x) m d }

def exchanged (x : Site) := input (b.extra x) d x ⊔ output (b.extra x) d x

theorem raw_at {x : Site} (hx : x ∈ b.anchor) :
    rawNet b m d c x = c.net x ⊔ rawAux b m d x := by
  simp [rawNet,rawAux,Blocking.net,hx,sup_assoc]

theorem raw_block (x : Site) :
    rawBlock b m d c x = (b.block x).sup c.net ⊔ rawAux b m d x := by
  rw [rawBlock,Blocking.enlarged,rawAux,sup_assoc]

theorem old_le (x : Site) : b.net c x ≤ rawNet b m d c x := le_sup_left

theorem new_le {x : Site} (hx : x ∈ b.anchor) : extra b m d x ≤ rawNet b m d c x := by
  rw [rawNet,ite_eq_left hx]
  exact le_sup_right

theorem packed_bounded {r : ℕ} (h : b.Bounded r) (hd : 0 < d) :
    (packed b m d).Bounded (max r (r * 2^m * d)) := by
  intro x hx
  refine ⟨fun i hi j hj ↦ ?_,?_⟩
  · obtain ⟨k,h₁,h₂⟩ := (h x hx).1 i hi j hj
    exact ⟨k,h₁.trans (le_max_left ..),h₂.trans (le_max_left ..)⟩
  · change (bigger (b.extra x) m d).dim ≤ _
    rw [size _ _ hd]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (h x hx).2)).trans (le_max_right ..)

theorem raw_modes (x : Site) :
    (rawNet b m d c x).1 = ((packed b m d).net c x).1 := by
  by_cases hx : x ∈ b.anchor
  · rw [raw_at b m d c hx,Blocking.net,ite_eq_left (show x ∈ (packed b m d).anchor from hx)]
    exact congrArg (fun S ↦ (c.net x).1 ∪ S) (modes (b.extra x) m x d)
  · simp [rawNet,Blocking.net,packed,hx]

theorem raw_aux_modes (x : Site) : (rawAux b m d x).1 = ((packed b m d).auxiliary x).1 :=
  modes _ _ _ _

theorem raw_block_modes (x : Site) :
    (rawBlock b m d c x).1 = ((packed b m d).enlarged c x).1 := by
  rw [raw_block]
  exact congrArg (fun S ↦ ((b.block x).sup c.net).1 ∪ S) (raw_aux_modes b m d x)

theorem extra_geometry : Geometric (extra b m d) := fun x ↦ located_add _ _ x _

theorem extra_disjoint (x y : Site) : Disjoint (b.net c x) (extra b m d y) := by
  by_cases h : x = y
  · subst y
    rw [Blocking.net,disjoint_sup_left]
    refine ⟨?_,?_⟩
    · apply Prod.disjoint_iff.mpr
      constructor
      · apply Finset.disjoint_left.mpr
        intro a ha hb
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j,_,e⟩ := Finset.mem_image.mp hb
        cases e
      · simp [Cell.net,Device.region,extra,add,label]
    · split
      · exact disjoint_add _ _ _ _
      · exact disjoint_bot_left
  · have hg : Geometric (b.net c ⊔ extra b m d) :=
      fun i ↦ (b.net_geometric c i).sup (extra_geometry b m d i)
    exact (hg.separated x y h).mono (show b.net c x ≤ _ from le_sup_left)
      (show extra b m d y ≤ _ from le_sup_right)

theorem separate (S T : Finset Site) :
    Disjoint (S.sup (b.net c)) (T.sup (extra b m d)) :=
  Finset.disjoint_sup_left.mpr fun i _ ↦ Finset.disjoint_sup_right.mpr fun j _ ↦
    extra_disjoint b m d c i j

theorem outside (i j : Site) : Disjoint (exchanged b d i) (c.net j) := by
  simp [Prod.disjoint_iff,exchanged,input,output,label,Cell.net,Device.region]

theorem global (hd : 1 < d) : ∃ w : U, BosonChange w ∧
    (∀ T : Finset Site, ∀ X ∈ localAlg (T.sup c.net), conjugate w X = X) ∧
    (∀ x ∈ b.anchor, Carries w (rawAux b m d x) ((packed b m d).auxiliary x) ∧
      Carries w ((packed b m d).auxiliary x) (rawAux b m d x)) ∧
    (∀ x ∈ b.anchor, Carries w (rawBlock b m d c x) ((packed b m d).enlarged c x)) ∧
    ∀ x, Carries w (rawNet b m d c x) ((packed b m d).net c x) := by
  let l := fun i ↦ input (b.extra i) d i
  let t := fun i ↦ output (b.extra i) d i
  have hj : Geometric (l ⊔ t) := fun _ ↦ located_boson _ _ _
  obtain ⟨w,hw,hh,hc⟩ := exchange_all (A := b.anchor) hj.separated
    (fun i _ ↦ local_change (b.extra i) i hd)
  have ho : (b.anchor.sup (l ⊔ t)).1 = ∅ := by
    have hT : ∀ S : Finset Site, (S.sup (l ⊔ t)).1 = ∅ := by
      intro S
      induction S using Finset.induction_on with
      | empty => rfl
      | @insert i S _ ih =>
        rw [Finset.sup_insert]
        change (∅ : Finset Address) ∪ (S.sup (l ⊔ t)).1 = ∅
        rw [ih,Finset.empty_union]
    exact hT _
  have hW : BosonChange w :=
    ⟨hh,(b.anchor.sup (l ⊔ t)).2,hw.mono ⟨ho.le,le_rfl⟩⟩
  have hf (T : Finset Site) (X) (hx : X ∈ localAlg (T.sup c.net)) : conjugate w X = X :=
    hw.fixes (Prod.disjoint_iff.mp (Finset.disjoint_sup_left.mpr fun i _ ↦
      Finset.disjoint_sup_right.mpr fun j _ ↦ outside b d c i j)) hx
  have ha (x : Site) (hx : x ∈ b.anchor) :=
    pack_aux (b.extra x) m x hW d (hc _ hx).1 (hc _ hx).2
  refine ⟨w,hW,hf,ha,fun i hi ↦ ?_,fun i ↦ ?_⟩
  · rw [raw_block]
    exact (Carries.fixed (hf (b.block i))).sup (ha i hi).1
  · have hs : Carries w (c.net i) (c.net i) := Carries.fixed (by
      simpa using hf {i})
    by_cases hi : i ∈ b.anchor
    · rw [raw_at b m d c hi,Blocking.net,ite_eq_left (show i ∈ (packed b m d).anchor from hi)]
      exact hs.sup (ha i hi).1
    · simpa [rawNet,Blocking.net,packed,hi] using hs

end Onsiteability.Pack
