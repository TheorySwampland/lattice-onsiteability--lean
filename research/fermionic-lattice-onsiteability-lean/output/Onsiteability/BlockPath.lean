import Onsiteability.PairCorrection
import Onsiteability.PairLayer
import Mathlib.Data.List.Chain

/-!
# A finite line of blocks in the physical gate metric

The order may be obtained by cutting a ring. No closing bond is required.
Every block carries a mode and both single blocks and adjacent pairs fit
in one gate of the prescribed diameter.
-/

noncomputable section
namespace Onsiteability.Cut

abbrev Block := Finset Site

def sites : List Block → Finset Site
  | [] => ∅
  | a :: l => a ∪ sites l

structure Path (n : Site → Region) (L r : ℕ) (l : List Block) : Prop where
  separate : l.Pairwise Disjoint
  chain : l.IsChain (fun a b ↦ Small L r (a ∪ b))
  mode : ∀ a ∈ l, (a.sup n).1.Nonempty
  size : ∀ a ∈ l, Small L r a

variable {n : Site → Region} {L r : ℕ} {a b : Block} {l : List Block}

theorem mem_sites (ha : a ∈ l) : a ⊆ sites l := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [sites]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Finset.subset_union_left
    · exact (ih ha).trans Finset.subset_union_right

theorem disjoint_sites (h : ∀ b ∈ l, Disjoint a b) : Disjoint a (sites l) := by
  induction l with
  | nil => rw [sites]; exact disjoint_bot_right
  | cons b l ih =>
    rw [sites]
    exact Finset.disjoint_union_right.mpr
      ⟨h b (List.mem_cons_self ..),ih (fun c hc ↦ h c (List.mem_cons_of_mem _ hc))⟩

theorem Path.tail (h : Path n L r (a::l)) : Path n L r l :=
  ⟨(List.pairwise_cons.mp h.separate).2,(List.isChain_cons.mp h.chain).2,
    fun b hb ↦ h.mode b (List.mem_cons_of_mem _ hb),
    fun b hb ↦ h.size b (List.mem_cons_of_mem _ hb)⟩

theorem Path.split (h : Path n L r (a::l)) : Disjoint a (sites l) :=
  disjoint_sites (List.pairwise_cons.mp h.separate).1

theorem Path.head (h : Path n L r (a::l)) : (a.sup n).1.Nonempty :=
  h.mode _ (List.mem_cons_self ..)

theorem Path.nonempty (h : Path n L r l) (ha : a ∈ l) : a.Nonempty := by
  have e := h.mode a ha
  by_contra! hn
  rw [hn,Finset.sup_empty] at e
  exact Finset.not_nonempty_empty e

theorem Path.bond (h : Path n L r (a::b::l)) : Small L r (a ∪ b) :=
  (List.isChain_cons_cons.mp h.chain).1

theorem Path.neighbor (h : Path n L r (a::b::l)) : Disjoint a b :=
  (List.pairwise_cons.mp h.separate).1 b (List.mem_cons_self ..)

theorem Path.away (h : Path n L r (a::b::l)) : Disjoint (a ∪ b) (sites l) := by
  have e := h.split
  rw [sites] at e
  exact Finset.disjoint_union_left.mpr ⟨(Finset.disjoint_union_right.mp e).2,h.tail.split⟩

theorem cons_valid {g : Gate} {xs : Layer} {S T : Block}
    (h : ValidLayer n S L r xs) (hs : S ⊆ T)
    (hg : g.Valid n T L r) (hd : Disjoint g.support S) :
    ValidLayer n T L r (g :: xs) := by
  refine ⟨List.pairwise_cons.mpr ⟨fun k hk ↦ ?_,h.1⟩,fun k hk ↦ ?_⟩
  · exact hd.mono_right (Finset.coe_subset.mp (h.2 k hk).2.1)
  · rcases List.mem_cons.mp hk with rfl|hk
    · exact hg
    · exact (h.enlarge (Finset.coe_subset.mpr hs)).2 k hk

theorem Path.bond_layer (h : Path n L r (a::b::l)) {u : U} {xs : Layer}
    (hu : LocalEven (a.sup n ⊔ b.sup n) u) (hx : ValidLayer n (sites l) L r xs) :
    ValidLayer n (sites (a::b::l)) L r (⟨a ∪ b,u⟩ :: xs) := by
  rw [sites,sites,← Finset.union_assoc]
  apply cons_valid hx Finset.subset_union_right _ h.away
  refine ⟨(h.nonempty (List.mem_cons_self ..)).mono Finset.subset_union_left,
    Finset.coe_subset.mpr Finset.subset_union_left,h.bond,?_⟩
  change LocalEven ((a ∪ b).sup n) u
  rw [Finset.sup_union]
  exact hu

end Onsiteability.Cut
