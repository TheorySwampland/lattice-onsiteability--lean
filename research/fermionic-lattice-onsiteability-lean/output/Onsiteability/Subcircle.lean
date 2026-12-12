import Onsiteability.FlowOverlap
import Onsiteability.OuterCut
import Onsiteability.DoublePatch

/-! # Remove all added sites and register factors from the index window -/

noncomputable section
namespace Onsiteability
open scoped Classical

theorem Separated.inf_subnet {n m : Site → Region} (s : Separated n) (le : ∀ i, m i ≤ n i)
    (S T : Finset Site) : S.sup m ⊓ T.sup n = (S ∩ T).sup m := by
  refine le_antisymm ?_ (le_inf (Finset.sup_mono Finset.inter_subset_left)
    ((Finset.sup_mono_fun (fun i _ ↦ le i)).trans (Finset.sup_mono Finset.inter_subset_right)))
  have e : S.sup m = (S ∩ T).sup m ⊔ (S \ T).sup m := by
    rw [← Finset.sup_union]
    congr 1
    ext x
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have h := (Prod.disjoint_iff.mpr (s.on_sets
    (show Disjoint (S \ T) T from Finset.sdiff_disjoint))).mono_left
      (Finset.sup_mono_fun fun i _ ↦ le i)
  rw [e,inf_sup_right,disjoint_iff.mp h,sup_bot_eq]
  exact inf_le_left

namespace CircleNet
variable {s z : CircleNet} {w : ℝ} {u : U}

theorem same_arc (sub : s.active ⊆ z.active) (le : ∀ i, s.n i ≤ z.n i)
    (c : ∀ i k, s.lift i k = z.lift i k) (a b : ℝ) :
    z.arc a b ⊓ s.whole = s.arc a b := by
  have eq : s.active ∩ z.slice a b = s.slice a b := by
    ext i
    rw [Finset.mem_inter,z.mem,s.mem]
    simp_rw [c]
    exact ⟨fun h ↦ ⟨h.1,h.2.2⟩,fun h ↦ ⟨h.1,sub h.1,h.2⟩⟩
  rw [inf_comm,arc,whole,z.separated.inf_subnet le,eq]
  rfl

theorem Range.subnet (h : s.Range u w) (k : z.Range u w) (hu : LocalEven s.whole u)
    (hw : 0 ≤ w) (p : 16*w ≤ s.period) (q : 16*w ≤ z.period)
    (sub : s.active ⊆ z.active) (le : ∀ i, s.n i ≤ z.n i)
    (c : ∀ i k, s.lift i k = z.lift i k) (t : ℝ) :
    z.flow u w t = s.flow u w t :=
  h.same_flow k hu hw p q ((Finset.sup_mono sub).trans (Finset.sup_mono_fun fun i _ ↦ le i))
    t (same_arc sub le c _ _) (same_arc sub le c _ _)

end CircleNet

/-- The physical sites of the closed Euclidean disk with no supplemental modes. -/
def plainCut (D : Disk) : Cut := ⟨D.sites 0,fun _ ↦ none⟩

namespace Disk
variable {D : Disk} {r : ℕ}

theorem plain_valid (D : Disk) (r : ℕ) : (plainCut D).Valid D r :=
  ⟨D.mono (neg_nonpos.mpr (Nat.cast_nonneg _)),D.mono (Nat.cast_nonneg _),
    fun _ _ _ h ↦ by cases h⟩

theorem plain_net (D : Disk) (r : ℕ) (c : Cell) : (plainCut D).net D r c = c.net := by
  funext x
  rw [Cut.net]
  split <;> simp [plainCut]

theorem plain_inside (D : Disk) (r : ℕ) : (plainCut D).inside ⊆ D.outer r :=
  D.mono (Nat.cast_nonneg _)

theorem plain_local {z : Cut} {c : Cell} {u : U} (e : (plainCut D).inside ⊆ z.inside)
    (h : LocalEven ((z.belt D r).sup (z.net D r c)) u)
    (k : LocalEven ((D.sites 0).sup c.net) u) :
    LocalEven (((plainCut D).belt D r).sup ((plainCut D).net D r c)) u := by
  have eq : D.sites 0 ∩ z.belt D r = (plainCut D).belt D r := by
    change D.sites 0 ⊆ z.inside at e
    rw [Cut.belt,← Finset.inter_assoc,Finset.inter_eq_left.mpr e]
    rfl
  have v := k.inf h
  rw [(z.geometric c D r).separated.inf_subnet (fun _ ↦ le_sup_left),eq,← D.plain_net r c] at v
  exact v

end Disk
end Onsiteability
