import Onsiteability.PullDisk

/-!
# Raising one measured interval to the working basis

There is no independent value of the half-interval discrepancy.
-/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {Z : G →* U} {Y : B → U} {R T : Region}
variable {A : Finset Site} {n m : Site → Region} {j k r : ℕ} {w : U}
variable {f : Family G} {D : Disk} {b : Cut} {C : B → B → Circuit}
variable {I : Arc} {i : IntervalChoice B} {u : Restriction B}

def raisedLift (s : Section e) (w : U) (X : B → U) (Z : G →* U) (g : B) :=
  act w (padLift s X Z g)

def pairIn (w : U) (a : B → B → U) (g h : B) := act w (a g h)
def tripleIn (w : U) (a : B → B → B → U) (g h k : B) := act w (a g h k)

theorem raised_withoutBulk :
    raisedLift s w (b.withoutBulk s w Y Z C).disk Z = Y := pull_pad

namespace IntervalChoice.Factors

theorem raised_gamma {c : Cell} (h : i.Factors u D r I c)
    (d : Disjoint (u.cut.inside.sup (u.cut.net D r c)) T) (q : Onsite e T Z)
    (s : Section e) (w : U) (g h' k : B) :
    gamma (raisedLift s w u.disk Z) (pairIn w (i.interval u D r I)) g h' k =
      act w (gamma u.disk (i.interval u D r I) g h' k) := by
  have m (z : G) (a b : B) : Commute (Z z) (i.interval u D r I a b) :=
    (q.1 z).commute (h.interval_range a b).localEven (Prod.disjoint_iff.mp d.symm)
  exact (recode_gamma w (padLift s u.disk Z) (i.interval u D r I) g h' k).trans
    (congrArg (act w) (gamma_pad s u.disk Z _ m g h' k))

theorem raised_laws (h : i.Factors u D r I f.cell) (a : u.Agrees D r f s)
    (d : Disjoint (u.cut.inside.sup (u.cut.net D r f.cell)) T) (q : Onsite e T Z)
    (w : U) (l : ∀ g h k, LocalEven (u.cut.endRegion D r f.cell I.start) (i.gammaL g h k)) :
    let Y := raisedLift s w u.disk Z
    let C := pairIn w (i.interval u D r I)
    let H := pairIn w i.leftPart
    (∀ g h k j, delta Y C H g h k j = act w (i.deltaL u D r I g h k j)) ∧
    (∀ g h k j, delta Y C C g h k j =
      act w (delta u.disk (i.interval u D r I) (i.interval u D r I) g h k j)) ∧
    ∀ g h k j, nu Y C H (tripleIn w i.gammaL) g h k j = act w (i.four u D r I g h k j) := by
  let R := u.cut.inside.sup (u.cut.net D r f.cell)
  have o (g k : B) : LocalEven R (i.interval u D r I g k) := (h.interval_range g k).localEven
  have t (g k : B) : LocalEven R (i.leftPart g k) :=
    (h.2.2 g k).2.1.local_value.mono (Finset.sup_mono Finset.inter_subset_left)
  have m (g h k : B) : LocalEven R (i.gammaL g h k) :=
    (l g h k).mono (Finset.sup_mono Finset.inter_subset_left)
  obtain ⟨_,v,x,y⟩ := interval_pad s d q (fun g ↦ (a.2 g).1.1.localEven) o t m
  dsimp only [IntervalChoice.deltaL,IntervalChoice.four]
  rw [← v,← x,← y]
  exact ⟨recode_delta w _ _ _,recode_delta w _ _ _,recode_nu w _ _ _ _⟩

end IntervalChoice.Factors
end Onsiteability
