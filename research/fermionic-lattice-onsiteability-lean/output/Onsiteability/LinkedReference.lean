import Onsiteability.LinkedSecond

/-!
# Covariant full-parity reference on the vertex light cone

The same site representation acts in both volumes. Its contribution
to the enlarged reference is essential on fresh odd observables.
-/

noncomputable section
namespace Onsiteability.Face

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}

namespace Setup
variable (H : Setup S q b C M) (L : Setup S q b C N)
variable {x : Site}

theorem reference_old (x : Site) (g : G) :
    Cut.AgreesOn (L.T g) (L.mesh.T g) (enlarged f.cell D x) := by
  have d := Finset.disjoint_sup_left.mpr (fun i (_ : i ∈ torus (2*n*N)) ↦
    (balanced_fresh f.cell D B x i).symm)
  intro X hx
  rw [L.pad.ref_eq,conjugate_mul,(L.pad.slot.1 g).fixes (Prod.disjoint_iff.mp d) hx]

theorem reference_new (hq : RegularCopy e q) (hx : x ∈ torus (2*n*N)) (g : G) :
    Cut.AgreesOn (L.T g) (q x g) (RegularNet.slot B 2 x) := by
  have a := site_product_on (RegularNet.geometric B 2).separated
    (fun i _ ↦ (hq.1 i).1.1) hx g
  intro X hX
  rw [L.pad.ref_eq,L.pad.product,conjugate_mul,a X hX]
  exact old_fixes (L.mesh.ref_all g).2.localEven B _ (((hq.1 x).1.1 g).ad_mem hX)

theorem linked_reference (hq : RegularCopy e q) (ha : a ≤ n) (i : Grid N) (g : G) :
    Interlaces (L.W i) (H.T g) (L.T g) (atVertex (balanced f.cell D B) n a S.start) := by
  refine Interlaces.aggregate fun x hx ↦ ?_
  have h := L.window i
  have h₀ := corner_sub pn H.mesh.positive a S.start hx
  have u := window_sub pn L.mesh.large (box_mono (by omega : 2*n ≤ 4*n)
    (home_offset pn S.large ha hx).1)
  have h₁ : placeAt n i x ∈ torus (2*n*N) :=
    Relabel.member (by have := L.mesh.positive; positivity) _ _
  obtain ⟨l,y,hy,p⟩ := tile_cases pn H.mesh.positive h₀
  have b : x ∈ tile n l := Finset.mem_image.mpr ⟨y,hy,p⟩
  obtain ⟨o,r⟩ := links_from i (corner_touches pn ha hx b)
  refine Interlaces.sup ?_ ?_
  · have m := (H.mesh.link_t L.mesh h r g).mono (Finset.le_sup b)
    exact m.replace (H.reference_old _ g) (L.reference_old _ g) (h.1.old S.period u).2.1
  have m := hq.2 _ _ _ (h.1.2 _ u) g
  exact (Interlaces.of_act m _).replace (H.reference_new hq h₀ g)
    (L.reference_new hq h₁ g) (h.1.regular u).2.1

theorem stationary (a : ℕ) (i : Grid N) (g : G) :
    Carries (L.T g) (atVertex (balanced f.cell D B) n a i)
      (atVertex (balanced f.cell D B) n a i) :=
  Carries.aggregate fun _ hx ↦ (L.pad.stationary g).zero_at (Finset.Subset.refl _)
    (corner_sub pn L.mesh.positive a i hx)

theorem linked_first (ha : a+(m+j) ≤ n) (i : Grid N) (g : B) (z : Quad B) :
    Interlaces (L.W i) (H.mesh.Z g (paint S.start z)) (L.mesh.Z g (paint i z))
      (atVertex (balanced f.cell D B) n a S.start) := by
  refine Interlaces.aggregate fun x hx ↦ ?_
  have e := (around_paint (by have := S.large; omega) S.start z).trans
    (around_paint (by have := L.mesh.large; omega) i z).symm
  refine H.mesh.linked_full L.mesh (L.window i) (corner_sub pn H.mesh.positive a S.start hx)
    (fun l y hy d ↦ ?_) e g
  exact corner_touches pn ha
    (corner_cone pn H.mesh.positive ha hx (tile_sub pn H.mesh.positive l hy) d) hy

end Setup
end Onsiteability.Face
