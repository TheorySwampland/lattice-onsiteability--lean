import Onsiteability.HomogeneousEnds
import Onsiteability.FourCocycle

/-! # Two-cap factorization for a finite-propagation even unitary -/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {d : Cut} {D : Disk} {I : Arc} {r R m : ℕ} {t : ℝ} {u : U}

theorem Disk.cap_mono (h : r ≤ R) : D.cap r t ⊆ D.cap R t := by
  intro i hi
  rw [cap,band,Finset.mem_filter] at hi ⊢
  obtain ⟨b,k,l,q⟩ := hi
  have z : (r:ℝ) ≤ R := by exact_mod_cast h
  refine ⟨Disk.collar_mono h b,k,?_⟩
  dsimp
  constructor <;> linarith

theorem Cut.cap_mono (h : r ≤ R) : d.capSites D r t ⊆ d.capSites D R t :=
  Finset.inter_subset_inter (Finset.Subset.refl _) (Disk.cap_mono h)

theorem Cut.ends_mono (h : r ≤ R) : d.ends D r I ⊆ d.ends D R I :=
  Finset.union_subset_union (Cut.cap_mono h) (Cut.cap_mono h)

theorem Cut.patch_ends (h : r+8*m ≤ R) (hd : 2*(R:ℝ) ≤ D.radius) :
    patch d.inside (d.ends D r I) m ⊆ d.ends D R I := by
  intro x hx
  obtain ⟨a,y,hy,j⟩ := mem_patch.mp hx
  rcases Finset.mem_union.mp hy with p|p
  · exact Finset.mem_union_left _ (Cut.patch_cap h hd (mem_patch.mpr ⟨a,y,p,j⟩))
  · exact Finset.mem_union_right _ (Cut.patch_cap h hd (mem_patch.mpr ⟨a,y,p,j⟩))

namespace Cut
variable {n : Site → Region} {A S T : Finset Site}

theorem cap_carries (g : Geometric n) (s : S ⊆ A) (sep : Disjoint (patch A S m) T)
    (p : Bidirectional n A m u) (v : LocalEven (S.sup n ⊔ T.sup n) u) :
    Carries u (S.sup n) (S.sup n) := by
  have small := sep.mono_left (patch_base s m)
  have q := Prod.disjoint_iff.mpr (g.separated.on_sets small)
  have w := Prod.disjoint_iff.mpr (g.separated.on_sets sep)
  intro X hx
  rw [← local_relative q,mem_relative]
  exact ⟨v.ad_mem (localAlg_mono le_sup_left hx),
    fun Y hy ↦ local_pair w Y hy _ (p.forward.patch g p.localEven s X hx)⟩

theorem patch_factor (g : Geometric n) (s : S ⊆ A) (sep : Disjoint (patch A S m) T)
    (p : Bidirectional n A m u) (v : LocalEven ((S ∪ T).sup n) u) :
    ∃ x y : U, EndpointPair (S.sup n) (T.sup n) x y ∧ u = x*y := by
  rw [Finset.sup_union] at v
  have h : Normalizes u (S.sup n) := le_antisymm (image_le (cap_carries g s sep p v))
    (le_image (cap_carries g s sep p.inv v.inv))
  exact h.split_homogeneous
    (Prod.disjoint_iff.mpr (g.separated.on_sets (sep.mono_left (patch_base s m)))) v

/-- Endpoint algebra inside the old disk with width equal to one buffer. -/
def capRegion (d : Cut) (D : Disk) (r : ℕ) (c : Cell) (x : ℝ) :=
  (d.capSites D (bufferNat r) x).sup (d.net D r c)

theorem factor_ends {c : Cell} (hd : D.Large r) (hI : D.Long r I)
    (p : Bidirectional (d.net D r c) d.inside m u) (h : m ≤ 11*(r*r))
    (v : LocalEven ((d.ends D (bufferNat r) I).sup (d.net D r c)) u) :
    ∃ x y : U, EndpointPair (d.capRegion D r c I.start)
      (d.capRegion D r c (I.start+I.length)) x y ∧ u = x*y := by
  have sep : Disjoint (d.capSites D (2*bufferNat r) I.start)
      (d.capSites D (2*bufferNat r) (I.start+I.length)) :=
    hI.caps.mono Finset.inter_subset_right Finset.inter_subset_right
  have w : bufferNat r + 8*m ≤ 2*bufferNat r := by have := bufferNat_step r; omega
  have b : bufferNat r ≤ 2*bufferNat r := by omega
  exact patch_factor (d.geometric c D r) Finset.inter_subset_left
    (sep.mono (patch_cap w hd.cap_room) (cap_mono b)) p v

end Cut
end Onsiteability
