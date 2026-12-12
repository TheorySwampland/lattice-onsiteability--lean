import Onsiteability.Stable
import Onsiteability.Cone
import Mathlib.Data.Finset.Lattice.Union

/-!
# Products of disjoint honest onsite representations

The product is taken in the physical graded algebra. We use only commuting
*even* unitary factors. This module also proves that the product at the
distinguished element is the full parity of the union, with no phase.
-/

noncomputable section
namespace Onsiteability

theorem modeParity_commute (x y : Address) : Commute (modeParity x) (modeParity y) := by
  by_cases h : x = y
  · subst y
    exact Commute.refl _
  have hx : LocalEven ({x}, ∅) (modeParity x) := modeParity_local (by simp)
  have hy : LocalEven ({y}, ∅) (modeParity y) := modeParity_local (by simp)
  exact hx.commute hy (by simp [Separate, h])

theorem regionParity_sup {R S : Region} (h : Disjoint R S) :
    regionParity (R ⊔ S) = regionParity R * regionParity S := by
  have hd := (Prod.disjoint_iff.mp h).1
  have hn : (R.1.toList ++ S.1.toList).Nodup := by
    refine List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩
    intro x hx y hy he
    subst y
    exact Finset.disjoint_left.mp hd (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy)
  have hp : (R.1 ∪ S.1).toList.Perm (R.1.toList ++ S.1.toList) :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hn).mpr fun _ ↦ by simp
  have hc := (hp.map modeParity).prod_eq'
    (List.pairwise_map.mpr (List.pairwise_of_forall modeParity_commute))
  rw [List.map_append, List.prod_append] at hc
  exact hc

variable {G B ι : Type} [Group G] [Group B] {e : Extension G B}

/-- The two commuting factors of the graded product. -/
def pairRep (v w : G →* U) (h : ∀ g k, Commute (v g) (w k)) : G →* U where
  toFun g := v g * w g
  map_one' := by rw [map_one, map_one, one_mul]
  map_mul' g k := by
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (v k), (h k g).eq, mul_assoc, mul_assoc]

theorem onsite_pair {R S : Region} {v w : G →* U} (hv : Onsite e R v)
    (hw : Onsite e S w) (h : Disjoint R S) :
    Onsite e (R ⊔ S) (pairRep v w (fun g k ↦
      (hv.1 g).commute (hw.1 k) (Prod.disjoint_iff.mp h))) :=
  ⟨fun g ↦ ((hv.1 g).mono le_sup_left).mul ((hw.1 g).mono le_sup_right),
   (congrArg₂ (· * ·) hv.2 hw.2).trans (regionParity_sup h).symm⟩

/-- Full ordered product as a function of the group element. -/
def onsiteProduct (l : List ι) (u : ι → G →* U) (g : G) : U :=
  (l.map (fun i ↦ u i g)).prod

theorem assemble [DecidableEq ι] {l : List ι} {R : ι → Region} {u : ι → G →* U}
    (hd : l.Pairwise fun i j ↦ Disjoint (R i) (R j)) (hn : l.Nodup)
    (hu : ∀ i ∈ l, Onsite e (R i) (u i)) :
    ∃ v : G →* U, Onsite e (l.toFinset.sup R) v ∧ ∀ g, v g = onsiteProduct l u g := by
  induction l with
  | nil =>
    refine ⟨1, ⟨fun _ ↦ LocalEven.one _, ?_⟩, fun _ ↦ rfl⟩
    exact (parity_bosonic (by simp)).symm
  | cons i l ih =>
    obtain ⟨hi, hd'⟩ := List.pairwise_cons.mp hd
    obtain ⟨hne, hn'⟩ := List.nodup_cons.mp hn
    obtain ⟨v, hv, he⟩ := ih hd' hn' (fun j hj ↦ hu j (List.mem_cons_of_mem _ hj))
    have hsep : Disjoint (R i) (l.toFinset.sup R) :=
      Finset.disjoint_sup_right.mpr fun j hj ↦ hi j (List.mem_toFinset.mp hj)
    have hx := hu i (List.mem_cons_self ..)
    rw [List.toFinset_cons, Finset.sup_insert]
    refine ⟨_, onsite_pair hx hv hsep, fun g ↦ ?_⟩
    change u i g * v g = u i g * onsiteProduct l u g
    rw [he]

/-- Disjoint products on any finite set, in the order used by the Atlas statement. -/
theorem assemble_finset {S : Finset ι} {R : ι → Region} {u : ι → G →* U}
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (R i) (R j))
    (hu : ∀ i ∈ S, Onsite e (R i) (u i)) :
    ∃ v : G →* U, Onsite e (S.sup R) v ∧ ∀ g, v g = onsiteProduct S.toList u g := by
  classical
  have hn := Finset.nodup_toList S
  have hp : S.toList.Pairwise (fun i j ↦ Disjoint (R i) (R j)) :=
    (List.nodup_iff_pairwise_ne.mp hn).imp_of_mem fun {i j} hi hj ↦
      hd i (Finset.mem_toList.mp hi) j (Finset.mem_toList.mp hj)
  simpa using assemble hp hn (fun i hi ↦ hu i (Finset.mem_toList.mp hi))

end Onsiteability
