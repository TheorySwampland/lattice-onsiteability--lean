import Onsiteability.DiskTensor

/-!
# A literal enlargement inside the allowed collar

This construction fixes the geometric cutoff and includes each old register
in the new net. Its scope is explicit: a re-encoding of finitely many qudits
as a single qudit requires a separate algebra isomorphism.
-/

noncomputable section
namespace Onsiteability

/-- New register names, boundary device list, and geometry of an extension.
The equations concern only the two underlying nets. -/
structure Collar (d : Cut) (D : Disk) (r : ℕ) (c : Cell) where
  pad : Site → Option Device
  add : Site → Region
  valid : Cut.Valid ⟨d.inside,pad⟩ D r
  net_eq : Cut.net ⟨d.inside,pad⟩ D r c = d.net D r c ⊔ add
  geometric : Geometric add
  disjoint : Disjoint (d.inside.sup (d.net D r c)) (d.inside.sup add)

namespace Collar
variable {d : Cut} {D : Disk} {r : ℕ} {c : Cell} (p : Collar d D r c)

def result : Cut := ⟨d.inside,p.pad⟩

theorem le_net (x : Site) : d.net D r c x ≤ p.result.net D r c x := by
  rw [result,p.net_eq]
  exact le_sup_left

theorem grow_end (t : ℝ) :
    d.endRegion D r c t ≤ p.result.endRegion D r c t :=
  Finset.sup_mono_fun fun i _ ↦ p.le_net i

theorem grow_circuit {C : Circuit} {S : Finset Site} (h : ValidCircuit (d.net D r c) S 0 r C) :
    ValidCircuit (p.result.net D r c) S 0 r C :=
  h.grow (fun i _ ↦ p.le_net i)

theorem index {u : U} (hu : LocalEven ((d.belt D r).sup (d.net D r c)) u) :
    p.result.IndexOne D r c u ↔ d.IndexOne D r c u := by
  have hs (a b : ℝ) : d.strip D r a b ⊆ d.belt D r :=
    Finset.inter_subset_inter (Finset.Subset.refl _) (D.band_subset r a b)
  have hsub : d.belt D r ⊆ d.inside := Finset.inter_subset_left
  have hd := p.disjoint.mono (Finset.sup_mono hsub) (Finset.sup_mono hsub)
  apply forall_congr'
  intro a
  unfold result
  rw [p.net_eq,Finset.sup_sup,Finset.sup_sup,Finset.sup_sup]
  exact indexOneAt_padding hd (Finset.sup_mono (hs _ _)) (Finset.sup_mono (hs _ _))
    (Finset.sup_mono (hs _ _)) (Finset.sup_mono (hs _ _)) hu

theorem totalRegion : p.result.inside.sup (p.result.net D r c) =
    d.inside.sup (d.net D r c) ⊔ d.inside.sup p.add := by
  rw [result,p.net_eq,Finset.sup_sup]

end Collar

namespace Restriction
variable {G B : Type} [Group G] [Group B] {e : Extension G B} (s : Section e)
  {F : Family G} {D : Disk} {r : ℕ} (a : Restriction B)
  (p : Collar a.cut D r F.cell) (V : G →* U)

/-- Change the lifts by the genuine complementary factor. The boundary
circuits are kept, including all gates and their exact phases. -/
def enlarged : Restriction B := ⟨p.result,padLift s a.disk V,a.boundary⟩

theorem enlarged_agrees (h : a.Agrees D r F s)
    (hv : Onsite e (a.cut.inside.sup p.add) V)
    (hq : ∀ g, DiskQCA p.add a.cut.inside r (V g)) :
    (a.enlarged s p V).Agrees D r F s := by
  refine ⟨p.valid,fun g ↦ ⟨?_,fun X hx ↦ ?_⟩⟩
  · change DiskQCA (p.result.net D r F.cell) a.cut.inside r (a.disk g * V (lift s g))
    rw [Collar.result,p.net_eq]
    exact DiskQCA.tensor p.disjoint (h.2 g).1 (hq _)
  · have hle : (D.core r).sup F.cell.net ≤ a.cut.inside.sup (a.cut.net D r F.cell) :=
      Finset.sup_le fun i hi ↦ Finset.le_sup_of_le (h.1.1 hi) le_sup_left
    change PlaneValue F _ X (conjugate (a.disk g * V (lift s g)) X)
    rw [conjugate_mul,(hv.1 _).fixes (Prod.disjoint_iff.mp p.disjoint.symm)
      (localAlg_mono hle hx)]
    exact (h.2 g).2 _ hx

theorem enlarged_omega (h : a.Agrees D r F s)
    (hv : Onsite e (a.cut.inside.sup p.add) V) (g k : B) :
    (a.enlarged s p V).omegaBoundary D r F s g k = a.omegaBoundary D r F s g k := by
  change defect s (regionParity (p.result.inside.sup (p.result.net D r F.cell)))
    (padLift s a.disk V) _ _ = _
  rw [p.totalRegion]
  exact defect_pad_disjoint s p.disjoint (fun i ↦ (h.2 i).1.1.localEven) hv g k

theorem enlarged_boundary (h : a.Agrees D r F s) (hb : a.BoundaryValid D r F s)
    (hv : Onsite e (a.cut.inside.sup p.add) V) :
    (a.enlarged s p V).BoundaryValid D r F s := by
  intro g k
  rw [a.enlarged_omega s p V h hv]
  obtain ⟨hi,hc,he⟩ := hb g k
  have hu := hc.local_value
  rw [he] at hu
  exact ⟨(p.index hu).mpr hi,p.grow_circuit hc,he⟩

end Restriction
end Onsiteability
