import Onsiteability.LiftFour

/-!
# Agreement of real and auxiliary lifts on the target interval

The cutoff extends ten buffers past the interval. Only the part of
a physical propagation cone returning to the original belt must be
inside this cutoff.
-/

noncomputable section
namespace Onsiteability.Passage
open Pentagon
open scoped Classical
variable {p : Passage} {j k : ℕ} {u : U} {X : Op}

theorem Motion.map (h : p.Motion k u) (hk : k ≤ 12) (hj : j+1 ≤ 1000)
    {a b : ℝ} (hx : X ∈ localAlg (p.region j a b)) :
    conjugate u X ∈ localAlg (p.region (j+1) a b) :=
  localAlg_mono (Finset.sup_mono (p.grow_sites j hj hk a b))
    ((show Bidirectional p.n p.d.inside _ _ from h).forward.patch p.geo
      (show Bidirectional p.n p.d.inside _ _ from h).localEven (p.sub j a b) _ hx)

theorem on_belt (p : Passage) {t : Site} {x y : ℝ}
    (hs : t ∈ p.sites j x y) (ht : t ∈ p.d.belt p.D p.r) :
    t ∈ p.original.slice (x-j*p.w) (y+j*p.w) := by
  simp only [sites,Cut.expanded,Finset.mem_inter,Disk.thick,Disk.band,Finset.mem_filter] at hs
  obtain ⟨_,_,n,l,h⟩ := hs
  rw [p.radius_cast] at l h
  exact p.original.mem.mpr ⟨ht,n,l,by
    change p.D.radius * (position t-p.D.center).arg + (n:ℝ)*p.D.circumference < _
    linarith⟩

theorem cutoff_agrees (p : Passage) {C : Circuit}
    (vc : ValidCircuit p.n (p.d.belt p.D p.r) 0 p.r C) (hj : j+1 ≤ 10)
    (hx : X ∈ localAlg (p.region j p.a p.b)) :
    conjugate (p.truncated C) X = conjugate (value C) X := by
  have hx' := localAlg_mono (Finset.sup_mono (f := p.n) (patch_base (p.sub j p.a p.b) 0)) hx
  refine (vc.patch p.geo.separated Finset.inter_subset_left ?_ hx').2.symm
  intro y hy hb
  have e : 0+p.r*p.r = 1*(p.r*p.r) := by omega
  rw [e] at hy
  have m := p.grow_sites j (by omega) (show 1 ≤ 12 by decide) p.a p.b hy
  have z := p.on_belt (p.sites_mono hj le_rfl le_rfl m) hb
  simpa only [Nat.cast_ofNat] using z

variable {B : Type}

/-- A genuine change of lifts given by a table of exact collar circuits. -/
structure Bridge (p : Passage) (a b : Restriction B) (C : B → Circuit) : Prop where
  circuit : ∀ g, ValidCircuit p.n (p.d.belt p.D p.r) 0 p.r (C g)
  change : ∀ g, b.disk g = value (C g) * a.disk g

abbrev part (p : Passage) (C : B → Circuit) (g : B) := p.truncated (C g)

namespace Bridge
variable {G : Type} [Group G] [Group B] {e : Extension G B} {s : Section e} {f : Family G}
  {a b : Restriction B} {i : IntervalChoice B} {C : B → Circuit}
  (h : p.Bridge a b C) (x : p.Reading s f a i)
include h x

theorem agree (g : B) (hj : j+2 ≤ 10) (hx : p.Local j p.a p.b u) :
    act (lifts a.disk (p.part C) g) u = act (b.disk g) u := by
  rw [lifts,h.change,← act_act,← act_act]
  have v := (x.disk g).move (by decide) hx (by omega)
  exact Subtype.ext (p.cutoff_agrees (h.circuit g) (by omega : (j+1)+1 ≤ 10)
    (show LocalEven _ _ from v).1)

theorem agree_pair (g k : B) (hj : j+3 ≤ 10) (hx : p.Local j p.a p.b u) :
    act (H (lifts a.disk (p.part C)) g k) u = act (H b.disk g k) u := by
  rw [H,H,← act_act,← act_act,h.agree x k (by omega) hx]
  have v : p.Motion 2 (b.disk k) := by
    rw [h.change]
    have q : p.Motion 1 (value (C k)) := by
      rw [Motion,one_mul]
      exact (diskQCA_of_circuit p.geo ((h.circuit k).enlarge
        (Finset.coe_subset.mpr Finset.inter_subset_left))).both
    exact q.mul (x.disk k)
  exact h.agree x g (by omega : (j+1)+2 ≤ 10) (v.move (by decide) hx (by omega))

end Bridge
end Onsiteability.Passage
