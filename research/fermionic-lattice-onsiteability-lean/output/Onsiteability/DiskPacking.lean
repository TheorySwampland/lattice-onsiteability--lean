import Onsiteability.BosonQCA
import Onsiteability.RetainedChoice

/-!
# One physical completion and one bosonic change of basis

All the data below are chosen without referring to any lifts or
boundary circuits. In particular the same change of basis acts on the
full disk, the defect table and both halves of each interval.
-/

noncomputable section
namespace Onsiteability.CommonDevice

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {d : Cut} {D : Disk} {r R : ℕ} {c : Cell}

structure Packing (e : Extension G B) (d : Cut) (D : Disk) (r R : ℕ) (c : Cell) where
  valid : d.Valid D r
  bound : outerBound r (Nat.card B) ≤ R
  site : Site → G →* U
  total : G →* U
  localAction : ∀ i, Onsite e (missing d D r (Nat.card B) c i) (site i) ∧
    Reference e (missing d D r (Nat.card B) c i) (site i)
  product : ∀ g, total g = onsiteProduct (D.outer r).toList site g
  onsite : Onsite e ((D.outer r).sup (missing d D r (Nat.card B) c)) total
  spread : ∀ g, DiskQCA (missing d D r (Nat.card B) c) (D.outer r) R (total g)
  w : U
  change : BosonChange w
  physical : ∀ S : Finset Site, ∀ X ∈ localAlg (S.sup c.net), conjugate w X = X
  coord : ∀ i ∈ D.outer r,
    Carries w (raw d D r (Nat.card B) c i) ((outerCut D r (Nat.card B)).net D R c i) ∧
    Carries w ((outerCut D r (Nat.card B)).net D R c i) (raw d D r (Nat.card B) c i)

namespace Packing

theorem exists_packing [Finite B] (he : Central e) (hd : d.Valid D r)
    (hr : outerBound r (Nat.card B) ≤ R) (c : Cell) : Nonempty (Packing e d D r R c) := by
  choose v hv using supplement he d D r c
  obtain ⟨V,ho,hp,hq⟩ := onsite_product_disk (A := D.outer r)
    (missing_geo d D r (Nat.card B) c) (fun i _ ↦ (hv i).1) R
  obtain ⟨w,u,h,f⟩ := exchange_cut hd (outer_le hr) (Nat.card_pos (α := B)) c
  exact ⟨⟨hd,hr,v,V,hv,hp,ho,hq,w,u,h,f⟩⟩

variable (p : Packing e d D r R c)

include p in
theorem width : beltBound r ≤ R := (le_max_left _ _).trans p.bound

include p in
theorem le : r ≤ R := outer_le p.bound

include p in
theorem separate :
    Disjoint (d.inside.sup ((d.retain D r).net D R c))
      ((D.outer r).sup (missing d D r (Nat.card B) c)) := by
  rw [d.retain_net D c p.le,← keep_total p.valid]
  exact disjoint ..

theorem forward {x : Site} (h : x ∈ d.inside) :
    Carries p.w ((d.retain D r).net D R c x) ((outerCut D r (Nat.card B)).net D R c x) := by
  rw [d.retain_net D c p.le]
  intro X hx
  refine (p.coord x (p.valid.2.1 h)).1 X (localAlg_mono ?_ hx)
  rw [raw,Pi.sup_apply,keep,ite_eq_left h]
  exact le_sup_left

theorem carry {S T : Finset Site} (h : S ⊆ d.inside) (k : S ⊆ T) :
    Carries p.w (S.sup ((d.retain D r).net D R c)) (T.sup ((outerCut D r (Nat.card B)).net D R c)) :=
  fun X hx ↦ localAlg_mono (Finset.sup_mono k)
    (Carries.aggregate (fun _ hi ↦ p.forward (h hi)) X hx)

theorem qca {u : U} (h : DiskQCA ((d.retain D r).net D R c) d.inside R u) (g : G) :
    DiskQCA ((outerCut D r (Nat.card B)).net D R c) (D.outer r) R (act p.w (u * p.total g)) :=
  p.change.disk (raw_geo d D r (Nat.card B) c) ((outerCut D r (Nat.card B)).geometric c D R)
    (fun x hx ↦ (p.coord x hx).1) (fun x hx ↦ (p.coord x hx).2)
    (DiskQCA.tensor (disjoint ..) (keep_disk p.valid p.le h) (p.spread g))

end Packing
end Onsiteability.CommonDevice
