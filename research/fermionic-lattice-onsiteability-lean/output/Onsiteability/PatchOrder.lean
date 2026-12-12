import Onsiteability.PeriodicGrid
import Onsiteability.Mobius

/-!
# A consistent last vertex for any interaction of bounded diameter

A global order compatible with translations of a torus is unnecessary.
Lift each small clique to a box around one of its vertices and use the
ordinary lexicographic order there. The criterion for the last vertex is
expressed solely by a common translated window on the torus.
-/

noncomputable section
namespace Onsiteability.Interaction
open Texture Finset

def earlier (z : Site) : Prop := z.1 < 0 ∨ (z.1 = 0 ∧ z.2 ≤ 0)

instance (z : Site) : Decidable (earlier z) := by unfold earlier; infer_instance

def near (n r : ℕ) (i : Square n) : Finset (Square n) :=
  (box r).image fun z ↦ i + reduce n z

def past (n r : ℕ) (i : Square n) : Finset (Square n) :=
  ((box r).filter earlier).image fun z ↦ i + reduce n z

variable {r n : ℕ}

theorem self_past (i : Square n) : i ∈ past n r i :=
  mem_image.mpr ⟨0,mem_filter.mpr ⟨by simp [mem_box],by simp [earlier]⟩,by simp⟩

theorem rep_unique (hn : 2*r < n) {x y : Site} (hx : x ∈ box r) (hy : y ∈ box r)
    (he : reduce n x = reduce n y) : x = y := by
  have hd : reduce n (x-y) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x-y).1 n).mp (congrArg Prod.fst hd)
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (x-y).2 n).mp (congrArg Prod.snd hd)
  have hxy : x = y + shift n (a,b) :=
    (sub_eq_iff_eq_add.mp (show x-y = shift n (a,b) from Prod.ext ha hb)).trans (add_comm _ _)
  have heq := congrArg (wrap n) hxy
  rwa [wrap_add_period,wrap_of_mem (box_subset hn hx),wrap_of_mem (box_subset hn hy)] at heq

theorem past_iff (hn : 2*r < n) {z : Site} (hz : z ∈ box r) (i : Square n) :
    i + reduce n z ∈ past n r i ↔ earlier z := by
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hw
    exact rep_unique hn h₁ hz (add_left_cancel he) ▸ h₂
  · exact fun h ↦ mem_image.mpr ⟨z,mem_filter.mpr ⟨hz,h⟩,rfl⟩

theorem max_lex {T : Type} {s : Finset T} (hne : s.Nonempty) (z : T → Site) :
    ∃ i ∈ s, ∀ j ∈ s, earlier (z j-z i) := by
  obtain ⟨a,ha,hx⟩ := exists_max_image s (fun i ↦ (z i).1) hne
  let t := s.filter fun i ↦ (z i).1 = (z a).1
  obtain ⟨i,hi,hy⟩ := exists_max_image t (fun j ↦ (z j).2) ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  refine ⟨i,hi,fun j hj ↦ ?_⟩
  have h := hx j hj
  simp only [earlier,Prod.fst_sub,Prod.snd_sub]
  by_cases hu : (z j).1 = (z a).1
  · have := hy j (mem_filter.mpr ⟨hj,hu⟩)
    omega
  · omega

theorem last_in_clique (hn : 4*r < n) {s : Finset (Square n)} (hne : s.Nonempty)
    (h : ∀ i ∈ s, s ⊆ near n r i) : ∃! i, i ∈ s ∧ s ⊆ past n r i := by
  classical
  obtain ⟨a,ha⟩ := hne
  have hu (i : Square n) : ∃ z ∈ box r, i ∈ s → a + reduce n z = i := by
    by_cases hi : i ∈ s
    · obtain ⟨z,hz,he⟩ := mem_image.mp (h a ha hi)
      exact ⟨z,hz,fun _ ↦ he⟩
    · exact ⟨0,by simp [mem_box],fun hm ↦ False.elim (hi hm)⟩
  choose z hz he using hu
  have cmp (i j : Square n) (hi : i ∈ s) (hj : j ∈ s) :
      j ∈ past n r i ↔ earlier (z j - z i) := by
    obtain ⟨u,h₁,h₂⟩ := mem_image.mp (h i hi hj)
    have hu' : reduce n (z j - z i) = reduce n u := by
      rw [map_sub]
      apply sub_eq_iff_eq_add.mpr
      apply add_left_cancel (a := a)
      rw [he j hj,add_comm (reduce n u),← add_assoc,he i hi,h₂]
    have hb : z j-z i ∈ box (2*r) := by
      have h₃ := mem_box.mp (hz i)
      have h₄ := mem_box.mp (hz j)
      rw [mem_box,Prod.fst_sub,Prod.snd_sub]
      omega
    have hd := rep_unique (n := n) (r := 2*r) (by omega) hb (box_mono (by omega) h₁) hu'
    rw [hd,← past_iff (by omega : 2*r < n) h₁ i,h₂]
  obtain ⟨i,hi,hh⟩ := max_lex ⟨a,ha⟩ z
  refine ⟨i,⟨hi,fun j hj ↦ (cmp i j hi hj).mpr (hh j hj)⟩,fun j hj ↦ ?_⟩
  have h₁ := hh j hj.1
  have h₂ := (cmp j i hj.1 hi).mp (hj.2 hi)
  simp only [earlier,Prod.fst_sub,Prod.snd_sub] at h₁ h₂
  have hj' : z j = z i := Prod.ext (by omega) (by omega)
  exact (he j hj.1).symm.trans ((congrArg (fun v ↦ a + reduce n v) hj').trans (he i hi))

end Onsiteability.Interaction
