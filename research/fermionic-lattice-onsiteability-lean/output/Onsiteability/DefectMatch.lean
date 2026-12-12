import Onsiteability.DefectCutoff

/-! # The full graded action of the raw defect on a common window -/

noncomputable section
namespace Onsiteability

theorem Cut.ratio_agree {u v : U} {L : Region} (e : ∀ X ∈ localAlg L, conjugate u X = conjugate v X)
    (I O V : Region) : ratio u L I O V = ratio v L I O V := by
  have h : image u (localAlg L) = image v (localAlg L) := by
    ext X
    rw [mem_image,mem_image]
    constructor
    · rintro ⟨Y,hy,rfl⟩
      exact ⟨Y,hy,(e Y hy).symm⟩
    · rintro ⟨Y,hy,rfl⟩
      exact ⟨Y,hy,e Y hy⟩
  rw [ratio,ratio,edge,edge,h]

namespace Family
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {L m : ℕ} {S A T : Finset Site}

def Gates (f : Family G) (s : Section e) (L m : ℕ) (T : Finset Site) :=
  ∀ g, ValidCircuit f.cell.net T 0 m (f.truncated s L T g)

theorem Gates.sub (h : f.Gates s L m T) (sub : A ⊆ T) : f.Gates s L m A := by
  intro g
  rw [← f.truncated_nested s L sub g]
  exact cutoff_valid (h g) A

theorem Gates.cut (h : f.Gates s L m T) (sub : A ⊆ T) (i : S ⊆ A)
    (win : ∀ y ∈ T, ∀ x ∈ S, close (3*m*(3*m)) x y → y ∈ A)
    (g k : B) (X : Op) (hx : X ∈ localAlg (S.sup f.cell.net)) :
    conjugate (f.theta s L T g k) X = conjugate (f.theta s L A g k) X := by
  obtain ⟨Y,hy,law⟩ := local_parity_input hx (omega s g k)
  rw [theta_value,theta_value,conjugate_mul,conjugate_mul,law T (i.trans sub),law A i]
  have z := localAlg_mono (Finset.sup_mono (f := f.cell.net) (patch_base (i.trans sub) 0)) hy
  have v : ∀ y ∈ patch T S (0+3*m*(3*m)), y ∈ T → y ∈ A := by
    rw [zero_add]
    intro y u _
    obtain ⟨t,x,a,c⟩ := mem_patch.mp u
    exact win y t x a c
  rw [← f.defect_nested s L sub g k]
  exact ((defect_valid h g k).patch f.cell.separated (Finset.Subset.refl _) v z).2

theorem Gates.matching (h : f.Gates s L m T) {C : Finset Site} (a : A ⊆ T) (c : C ⊆ T)
    (l : S ⊆ A) (k : S ⊆ C)
    (win : ∀ x ∈ S, ∀ y, close (3*m*(3*m)) x y → (y ∈ A ↔ y ∈ C))
    (g j : B) (X : Op) (hx : X ∈ localAlg (S.sup f.cell.net)) :
    conjugate (f.theta s L A g j) X = conjugate (f.theta s L C g j) X := by
  have H := h.sub (Finset.union_subset a c)
  have v (y : Site) (hy : y ∈ A ∪ C) (x : Site) (hx : x ∈ S)
      (q : close (3*m*(3*m)) x y) : y ∈ A ∧ y ∈ C :=
    (Finset.mem_union.mp hy).elim (fun t ↦ ⟨t,(win x hx y q).mp t⟩)
      (fun t ↦ ⟨(win x hx y q).mpr t,t⟩)
  exact (H.cut Finset.subset_union_left l (fun y hy x h q ↦ (v y hy x h q).1) g j X hx).symm.trans
    (H.cut Finset.subset_union_right k (fun y hy x h q ↦ (v y hy x h q).2) g j X hx)

end Family
end Onsiteability
