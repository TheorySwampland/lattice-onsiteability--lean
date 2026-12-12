import Onsiteability.Supply
import Onsiteability.AssignMode

/-!
# Read the old field together with the nearest auxiliary quotient label

The old resolution is refined by the independently measured anchor
labels. Auxiliary labels can repeat on different coarse cells, so no
surjectivity onto the larger product alphabet is assumed.
-/

noncomputable section
namespace Onsiteability.Pack

open Density Texture

variable {B G I J L : Type} [Group G] [Group B] [Fintype B] [Fintype I] [Fintype J]
  {e : Extension G B} {s : Section e} {d n r m : ℕ} {c : Cell} {b : Blocking (d*n)}
  {W : G →* U} (p : Readout L I (b.net c) (d*n) d n r)
  {q : Resolution (b.anchor.sup (labelNet (Nat.card B))) J}
  {read : J → Site → B} (h : ExtraAction s b m W q read)
  {α : Square n → Site} (ha : ∀ v, α v ∈ b.anchor)
  (hw : ∀ z, α (reduce n z) ∈ window (d*n) r (shift d z))

theorem aux_le_all (b : Blocking (d*n)) (c : Cell) (m t : ℕ) :
    b.anchor.sup (labelNet t) ≤ (torus (d*n)).sup (rawNet b m t c) :=
  Finset.sup_le fun i hi ↦ Finset.le_sup_of_le (b.block_subset_torus hi (b.rooted _ hi))
    ((label_le b m t i).trans (new_le b m t c hi))

theorem aux_disjoint (b : Blocking (d*n)) (c : Cell) (t : ℕ) :
    Disjoint ((torus (d*n)).sup (b.net c)) (b.anchor.sup (labelNet t)) :=
  (separate b 0 t c _ _).mono_right (Finset.sup_mono_fun (fun i _ ↦ label_le _ _ _ i))

omit [Group B] [Fintype B] in
theorem pair_periodic {w : Config L} (hp : Density.Periodic n w)
    (b : Square n → B) : Density.Periodic n (fun z ↦ (w z,b (reduce n z))) := by
  have hm (v : Site) : reduce n (n • v) = 0 := by
    rw [map_nsmul]
    ext <;> simp [nsmul_eq_mul]
  constructor
  · funext z
    refine Prod.ext (congrFun hp.1 _) ?_
    simp only [translate,map_add,hm,zero_add]
  · funext z
    refine Prod.ext (congrFun hp.2 _) ?_
    simp only [translate,map_add,hm,zero_add]

def withLabel (h : ExtraAction s b m W q read) (ha : ∀ v, α v ∈ b.anchor)
    (hw : ∀ z, α (reduce n z) ∈ window (d*n) r (shift d z)) :
    Readout (L × B) (I × J) (rawNet b m (Nat.card B) c) (d*n) d n r where
  toResolution := (p.toResolution.joint q (aux_disjoint b c _)).promote
    (sup_le (Finset.sup_mono_fun (fun i _ ↦ old_le _ _ _ _ i)) (aux_le_all _ _ _ _))
  label j z := (p.label j.1 z, read j.2 (α (reduce n z)))
  periodic j := pair_periodic (p.periodic j.1) (fun v ↦ read j.2 (α v))
  test z i j hij := by
    have hcomm (a : I × J) : Commute (p.P a.1) (q.P a.2) :=
      p.toResolution.commute q (aux_disjoint b c _) _ _
    by_cases he : p.label i.1 z = p.label j.1 z
    · have hn : read i.2 (α (reduce n z)) ≠ read j.2 (α (reduce n z)) :=
        fun e ↦ hij (Prod.ext he e)
      obtain ⟨Z,hz,ho,h₁,h₂⟩ := h.1 _ _ _ (ha _) hn
      have hm := Finset.le_sup_of_le (hw z)
        ((label_le b m (Nat.card B) _).trans (new_le b m _ c (ha _)))
      refine ⟨Z,localAlg_mono hm hz,ho,?_,?_⟩
      · change (p.P i.1 * q.P i.2) * Z = p.P i.1 * q.P i.2
        rw [mul_assoc,h₁]
      · change Z * (p.P j.1 * q.P j.2) = 0
        rw [(hcomm j).eq,← mul_assoc,h₂,zero_mul]
    · obtain ⟨Z,hz,ho,h₁,h₂⟩ := p.test _ _ _ he
      refine ⟨Z,localAlg_mono (Finset.sup_mono_fun (fun i _ ↦ old_le b m _ c i)) hz,ho,?_,?_⟩
      · change (p.P i.1 * q.P i.2) * Z = p.P i.1 * q.P i.2
        rw [(hcomm i).eq,mul_assoc,h₁]
      · change Z * (p.P j.1 * q.P j.2) = 0
        rw [← mul_assoc,h₂,zero_mul]

end Onsiteability.Pack
