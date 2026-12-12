import Onsiteability.UnpadRange

/-! # The physical restriction with only collar ancillas -/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {Z : G →* U} {Y : B → U} {R T : Region}
variable {A : Finset Site} {n m : Site → Region} {j k r : ℕ} {w : U}
variable {f : Family G} {D : Disk} {b : Cut} {C : B → B → Circuit}

def Cut.withoutBulk (b : Cut) (s : Section e) (w : U) (Y : B → U)
    (Z : G →* U) (C : B → B → Circuit) : Restriction B :=
  ⟨b,pullDisk s w Y Z,C⟩

theorem Cut.withoutBulk_agrees (valid : b.Valid D r) (q : Onsite e T Z)
    (d : Disjoint (b.inside.sup (b.net D r f.cell)) T)
    (l : ∀ x, b.net D r f.cell x ≤ m x)
    (h : b.inside.sup m = b.inside.sup (b.net D r f.cell) ⊔ T)
    (geo : Geometric m) (x : Bidirectional m b.inside j w)
    (a : ∀ g, Bidirectional m b.inside k (Y g)) (room : j+k+j ≤ r*r)
    (p : ∀ g X, X ∈ localAlg T →
      conjugate (act w⁻¹ (Y g)) X = conjugate (Z (lift s g)) X)
    (u : ∀ g X, X ∈ localAlg ((D.core r).sup f.cell.net) →
      PlaneValue f (lift s g) X (conjugate (act w⁻¹ (Y g)) X)) :
    (b.withoutBulk s w Y Z C).Agrees D r f s := by
  have y := unpad_range q d l h (fun g ↦ (x.inv.act (a g) geo).widen room) p
  refine ⟨valid,fun g ↦ ⟨⟨(y g).localEven.supported,(y g).forward,(y g).backward⟩,?_⟩⟩
  have inc : (D.core r).sup f.cell.net ≤ b.inside.sup (b.net D r f.cell) :=
    Finset.sup_le fun z hz ↦ Finset.le_sup_of_le (valid.1 hz) le_sup_left
  intro X hx
  change PlaneValue _ _ _ (conjugate (pullDisk s w Y Z g) X)
  rw [pullDisk,(unpad_action d q (fun g ↦ (y g).localEven) g X (localAlg_mono inc hx)).1]
  exact u g X hx

theorem Cut.withoutBulk_boundary (hd : D.Large r) (q : Onsite e T Z)
    (d : Disjoint (b.inside.sup (b.net D r f.cell)) T)
    (h : b.inside.sup m = b.inside.sup (b.net D r f.cell) ⊔ T)
    (x : LocalEven (b.inside.sup m) w) (a : ∀ g, LocalEven (b.inside.sup m) (Y g))
    (p : ∀ g X, X ∈ localAlg T →
      conjugate (act w⁻¹ (Y g)) X = conjugate (Z (lift s g)) X)
    (hc : ∀ g k, ValidCircuit (b.net D r f.cell) (b.belt D r) 0 r (C g k) ∧
      value (C g k) = act w⁻¹ (defect s (regionParity (b.inside.sup m)) Y g k)) :
    (b.withoutBulk s w Y Z C).BoundaryValid D r f s := by
  apply (Restriction.boundary_iff hd).mpr
  intro g k
  refine ⟨(hc g k).1,?_⟩
  change value (C g k) = defect s (regionParity _) (pullDisk s w Y Z) g k
  rw [h] at x a hc
  exact (hc g k).2.trans (pull_defect q d x a p g k).symm

end Onsiteability
