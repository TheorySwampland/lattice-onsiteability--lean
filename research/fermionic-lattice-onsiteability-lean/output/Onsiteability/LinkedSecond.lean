import Onsiteability.ControlSite

/-! # Transport the entire edge product in both directions near a vertex -/

noncomputable section
namespace Onsiteability.Face

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}

namespace Setup
variable (H : Setup S q b C M) (L : Setup S q b C N)
variable {x : Site} {i : Grid N}

theorem linked_second_at (size : vertexSize b r j m ≤ n)
    (room : a+b ≤ n) (hx : x ∈ corner n a S.start) (i : Grid N) (z : Quad B) :
    let A := H.secondGate (paint S.start z)
    let U := L.secondGate (paint i z)
    let R := balanced f.cell D B x
    Interlaces (L.W i) A U R ∧ Interlaces (L.W i) A⁻¹ U⁻¹ R := by
  have b' : x ∈ box (4*n) := box_mono (by omega : 2*n ≤ 4*n)
    (home_offset pn S.large (by omega) hx).1
  have h := ((L.window i).1.site S.period (window_sub pn L.mesh.large b')).2.1
  let r' := edgeMargin b (radius r j m)
  by_cases e : ∃ l : Bond M, x ∈ arena n b r' l
  · obtain ⟨⟨d,l⟩,hl⟩ := e
    obtain ⟨o,u⟩ := links_from i (anchor_touches pn H.mesh.positive room hx hl)
    have t := (u.arena_iff pn L.mesh.large d (by omega : b ≤ n) r' b').mpr hl
    exact (H.site_gate size (paint S.start z) (d,l) hl).align
      (L.site_gate size (paint i z) (d,o) t) h (H.linked_gate L size u d z)
  have d := mt (corner_hits pn S.large L.mesh.large room hx i r') e
  exact (H.site_free (paint S.start z) e).align (L.site_free (paint i z) d) h (act_one _)

theorem linked_second (size : vertexSize b r j m ≤ n)
    (room : a+b ≤ n) (i : Grid N) (z : Quad B) :
    let A := H.secondGate (paint S.start z)
    let U := L.secondGate (paint i z)
    let R := atVertex (balanced f.cell D B) n a S.start
    Interlaces (L.W i) A U R ∧ Interlaces (L.W i) A⁻¹ U⁻¹ R := by
  have e (x) (hx : x ∈ corner n a S.start) := H.linked_second_at L size room hx i z
  exact ⟨Interlaces.aggregate (fun _ hx ↦ (e _ hx).1),
    Interlaces.aggregate (fun _ hx ↦ (e _ hx).2)⟩

theorem corner_index (ha : a ≤ n) (i : Grid N) :
    Reindexes (L.W i) (atVertex (balanced f.cell D B) n a S.start)
      (atVertex (balanced f.cell D B) n a i) := by
  have sub : corner n a S.start ⊆ torus (2*n*N) :=
    fun _ hx ↦ window_sub pn L.mesh.large
      (box_mono (by omega : 2*n ≤ 4*n) (home_offset pn S.large ha hx).1)
  have v := (L.window i).1.patch S.period sub
  rw [Mesh.start,corner_map pn S.large ha] at v
  exact v

end Setup
end Onsiteability.Face
