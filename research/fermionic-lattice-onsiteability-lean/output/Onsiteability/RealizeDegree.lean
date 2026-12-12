import Onsiteability.AttachmentDegree

/-! # Realization of the coboundary action by actual interval choices -/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {F : Family G} {D : Disk} {r : ℕ} {I : Arc} {a : Restriction B}
  {i : IntervalChoice B} {b : B → B → B → Bit}

theorem IntervalChoice.degree_from_wide (he : Central e) (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s) (hf : i.Factors a D r I F.cell)
    (h : ∀ g k l, EndDegree (a.cut.endpoint D r F.cell I.start)
      (gamma a.disk (i.interval a D r I) g k l) (b g k l)) : i.HasDegree a D r I F.cell b := by
  intro g k l
  have p := gamma_factors he hd hI ha hb hf g k l
  obtain ⟨v,hv,_⟩ := Cut.cap_degree hI p
  rw [← (hv.inclusion hd hI p).unique (h g k l)]
  exact hv

namespace OddEndpoint
open RegularNet

theorem realize_degree (he : Central e) (hd : D.Large r) (hI : D.Long r I)
    (ha : a.Agrees D r F s) (hb : a.BoundaryValid D r F s) (hf : i.Factors a D r I F.cell)
    (hi : i.HasDegree a D r I F.cell b)
    {A : Finset Site} (hs : A ⊆ a.cut.belt D r) {p : Collar a.cut D r F.cell}
    (hp : p.add = partialNet B A) {V : G →* U} (hv : Onsite e (a.cut.inside.sup p.add) V)
    (hq : ∀ g, DiskQCA p.add a.cut.inside r (V g)) (room : Room i r)
    (P : SlotPath a.cut D r I A i.split) (χ : B → B → Bit) :
    let a' := a.enlarged s p V
    ∃ j : IntervalChoice B, j.Factors a' D r I F.cell ∧ j.split = i.split ∧
      j.HasDegree a' D r I F.cell (fun g h k ↦ b g h k * binaryBoundary χ g h k) := by
  let a' := a.enlarged s p V
  have ha' := a.enlarged_agrees s p V ha hv hq
  have hb' := a.enlarged_boundary s p V ha hb hv
  have hf' := IntervalChoice.enlarged_factors s p V hf
  have hi' := hi.extend he hd hI ha hb hf p hv
  have u : mode 1 P.i ∈ (a'.cut.capRegion D r F.cell I.start).1 :=
    (p.result.endRegion_le_cap D r F.cell _).1
      ((SlotPath.end_le hp hs P.start.1 P.start.2).1 (by simp [slot]))
  have v : mode 1 P.k ∈ (a'.cut.capRegion D r F.cell (I.start+I.length)).1 :=
    (p.result.endRegion_le_cap D r F.cell _).1
      ((SlotPath.end_le hp hs P.finish.1 P.finish.2).1 (by simp [slot]))
  obtain ⟨j,hj,ct,eq⟩ := insert_cochain hb hf hs hp room P χ V
  refine ⟨j,hj,ct,IntervalChoice.degree_from_wide he hd hI ha' hb' hj ?_⟩
  intro g h k
  rw [eq]
  exact IntervalChoice.degree_change he hd hI ha' hb' hf'
    (P := cord χ (mode 1 P.i) (mode 1 P.k)) (χ := χ) (d := b)
    (fun x y ↦ cord_pair u v (χ x y))
    (fun x y ↦ cord_degree (a'.cut.separate_caps F.cell hI) u v (χ x y)) hi' g h k

end OddEndpoint
end Onsiteability
