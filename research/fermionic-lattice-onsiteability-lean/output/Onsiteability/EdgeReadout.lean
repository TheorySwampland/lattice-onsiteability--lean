import Onsiteability.VertexNeighbor

/-! # Both directions of the edge control read only the incident labels -/

noncomputable section
namespace Onsiteability
open scoped Classical

namespace Parallel
variable {ι : Type} {I : Finset ι} {u v : ι → U} {A : ι → Finset Site}
  {t : Site → Region} {x : Site}

theorem site_agree (g : Separated t)
    (d : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j))
    (h : ∀ i ∈ I, LocalEven ((A i).sup t) (u i))
    (k : ∀ i ∈ I, LocalEven ((A i).sup t) (v i))
    (e : ∀ i ∈ I, x ∈ A i → u i = v i) :
    Cut.AgreesOn (over I u) (over I v) (t x) := by
  have r (i) (hi : i ∈ I) (j) (hj : j ∈ I) (ne : i ≠ j) :
      Disjoint ((A i).sup t) ((A j).sup t) :=
    Prod.disjoint_iff.mpr (g.on_sets (d i hi j hj ne))
  intro X hx
  by_cases p : ∃ i ∈ I, x ∈ A i
  · obtain ⟨i,hi,a⟩ := p
    have m := localAlg_mono (Finset.le_sup (f := t) a) hx
    rw [on_one r h hi X m,on_one r k hi X m,e i hi a]
  have q : Disjoint (I.sup fun i ↦ (A i).sup t) (t x) :=
    Finset.disjoint_sup_left.mpr fun i hi ↦ Finset.disjoint_sup_left.mpr fun y hy ↦
      g y x (fun f ↦ p ⟨i,hi,f ▸ hy⟩)
  exact ((local_over h).fixes (Prod.disjoint_iff.mp q) hx).trans
    ((local_over k).fixes (Prod.disjoint_iff.mp q) hx).symm

theorem site_both (g : Separated t)
    (d : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j))
    (h : ∀ i ∈ I, LocalEven ((A i).sup t) (u i))
    (k : ∀ i ∈ I, LocalEven ((A i).sup t) (v i))
    (e : ∀ i ∈ I, x ∈ A i → u i = v i) :
    Cut.AgreesOn (over I u) (over I v) (t x) ∧
    Cut.AgreesOn (over I u)⁻¹ (over I v)⁻¹ (t x) := by
  have r (i) (hi : i ∈ I) (j) (hj : j ∈ I) (ne : i ≠ j) :
      Disjoint ((A i).sup t) ((A j).sup t) :=
    Prod.disjoint_iff.mpr (g.on_sets (d i hi j hj ne))
  refine ⟨site_agree g d h k e,?_⟩
  rw [← inv r h,← inv r k]
  exact site_agree g d (fun i hi ↦ (h i hi).inv) (fun i hi ↦ (k i hi).inv)
    (fun i hi a ↦ congrArg Inv.inv (e i hi a))

end Parallel

namespace Face
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {N n D j k r m b : ℕ} {f : Family G} {v R q : Site → G →* U}
  {A T Q A' T' : G →* U} {Y : Grid N → G → U} {P : Grid N → G →* U}
  {E : Side → Grid N → B → B → Circuit}
variable {c : Cell} {J a : ℕ} {x : Site} {z z' : Grid N → B} {i : Grid N}

namespace OpenGates
variable (H : OpenGates s c D n b J A T Y P E) (pn : 0 < n) (room : edgeMargin b J ≤ n)
include H pn room

theorem site (h : Nearby n b x z z') :
    Cut.AgreesOn (second E z) (second E z') (balanced c D B x) ∧
    Cut.AgreesOn (second E z)⁻¹ (second E z')⁻¹ (balanced c D B x) := by
  have m : b ≤ edgeMargin b J := Nat.le_add_right ..
  let S := arena n b (edgeMargin b J) (N := N)
  have d (l) (_ : l ∈ bonds N) (i) (_ : i ∈ bonds N) (u : l ≠ i) :
      Disjoint (S l) (S i) := arena_disjoint pn m room u
  have v (y : Grid N → B) (l) (_ : l ∈ bonds N) :
      LocalEven ((S l).sup (balanced c D B)) (value (select E y l)) := (H _ _ _ _).2.1.local_value
  exact Parallel.site_both (balanced_geo _ _ _).separated d (v z) (v z')
    fun l _ hx ↦ congrArg value (select_nearby pn E h l hx)

theorem corner_read (p : 0 < N) (ha : a+b ≤ n) (e : around i z = around i z') :
    Cut.AgreesOn (second E z) (second E z') (atVertex (balanced c D B) n a i) ∧
    Cut.AgreesOn (second E z)⁻¹ (second E z')⁻¹ (atVertex (balanced c D B) n a i) := by
  have h (x) (hx : x ∈ corner n a i) := H.site pn room (around_nearby pn p ha hx e)
  exact ⟨Cut.AgreesOn.aggregate (fun _ hx ↦ (h _ hx).1),
    Cut.AgreesOn.aggregate (fun _ hx ↦ (h _ hx).2)⟩

end OpenGates
end Face
end Onsiteability
