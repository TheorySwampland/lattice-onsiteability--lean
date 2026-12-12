import Onsiteability.ChangeExtension
import Onsiteability.UniformDegree

/-!
# Fix one actual product of regular representations before choosing a lift

The band records the physical net and its onsite product. It carries no
interval choice, measured obstruction or assumption that a test passes.
-/

noncomputable section
namespace Onsiteability.RegularNet

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {D : Disk} {d : Cut} {r R : ℕ} {c : Cell}

structure Band (e : Extension G B) (d : Cut) (D : Disk) (r R : ℕ) (c : Cell) where
  q : Collar (d.retain D r) D R c
  site : Site → G →* U
  total : G →* U
  bound : regularBound B r ≤ R
  sub : innerBand D r ⊆ d.belt D R
  net : q.add = partialNet B (innerBand D r)
  localAction : ∀ i, Onsite e (q.add i) (site i) ∧ Reference e (q.add i) (site i)
  product : ∀ g, total g = onsiteProduct d.inside.toList site g
  onsite : Onsite e (d.inside.sup q.add) total
  spread : ∀ g, DiskQCA q.add d.inside R (total g)
  twist : ∀ i ∈ innerBand D r, SpinTwist total (mode 1 i) (label B 1 i)

namespace Band

theorem exists_band [Finite B] (s : Section e) (he : Central e) (c : Cell)
    (h : d.Valid D r) (hr : regularBound B r ≤ R) : Nonempty (Band e d D r R c) := by
  obtain ⟨u,_,w⟩ := regularBound_spec B r
  have le := (Nat.le_add_right r 6).trans (u.trans hr)
  have sub := Cut.inner_subset h (u.trans hr)
  obtain ⟨p,v,V,hv,hV,hp,ho,hq,ht⟩ := product_action s he c (Cut.retain_valid h le)
    sub (d.retain_empty D r) (w.trans hr)
  exact ⟨⟨p,v,V,hr,sub,hp,hv,hV,ho,hq,ht⟩⟩

variable (p : Band e d D r R c)

def extend (s : Section e) (a : Restriction B) : Restriction B :=
  a.backed p.q.result s p.total

theorem disk (s : Section e) (a : Restriction B) (g : B) :
    (p.extend s a).disk g = a.disk g * onsiteProduct d.inside.toList p.site (lift s g) := by
  change a.disk g * p.total (lift s g) = _
  rw [p.product]

include p in
theorem width : beltBound r ≤ R := (regularBound_spec B r).2.1.trans p.bound

include p in
theorem le : r ≤ R := (Nat.le_add_right r 6).trans ((regularBound_spec B r).1.trans p.bound)

variable {f : Family G} {s : Section e} {a : Restriction B} {I : Arc}

theorem preserves (p : Band e d D r R f.cell) (hd : D.Large R) (ec : a.cut = d)
    (ha : a.Agrees D r f s) (hb : a.BoundaryValid D r f s) :
    (p.extend s a).Agrees D R f s ∧ (p.extend s a).BoundaryValid D R f s ∧
      (∀ g k, (p.extend s a).omegaBoundary D R f s g k = a.omegaBoundary D r f s g k) := by
  obtain ⟨h,b,v,_⟩ := Restriction.backing hd p.width p.q p.onsite p.spread ec ha hb
  exact ⟨h,b,v⟩

theorem valid (p : Band e d D r R f.cell) (hd : D.Large R) (ec : a.cut = d)
    (ha : a.Agrees D r f s) (hb : a.BoundaryValid D r f s) (hI : D.Long R I)
    {i : IntervalChoice B} (hi : i.Valid a D r I f.cell) :
    ∃ j : IntervalChoice B, j.Valid (p.extend s a) D R I f.cell := by
  subst d
  obtain ⟨j,_,hj,_⟩ := hi.move hd p.width hI ha hb hI.midpoint.1 hI.midpoint.2
  have a' : (a.retained D r a.boundary).Agrees D R f s := ha.retained p.le
  exact ⟨j,IntervalChoice.enlarged_valid (a := a.retained D r a.boundary) (F := f)
    (i := j) s p.q p.total a' p.onsite hj⟩

end Band
end Onsiteability.RegularNet
