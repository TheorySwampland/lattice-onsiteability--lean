import Onsiteability.LinkedCorner

/-! # Resolve a site of a disjoint parallel product, in either direction -/

noncomputable section
namespace Onsiteability

def BothActions (u v : U) (R : Region) :=
  Cut.AgreesOn u v R ∧ Cut.AgreesOn u⁻¹ v⁻¹ R

theorem Cut.AgreesOn.both {u v : U} {R : Region} (e : AgreesOn u v R)
    (h : LocalEven R v) : BothActions u v R := by
  refine ⟨e,fun X hx ↦ ?_⟩
  have k := e _ (h.inv.ad_mem hx)
  rw [← conjugate_mul v v⁻¹,mul_inv_cancel,conjugate_one] at k
  exact (congrArg (conjugate u⁻¹) k).symm.trans
    (by rw [← conjugate_mul u⁻¹ u,inv_mul_cancel,conjugate_one])

theorem BothActions.align {u v a b w : U} {R T : Region}
    (h : BothActions u a R) (k : BothActions v b T) (p : Carries w R T)
    (e : act w a = b) :
    Interlaces w u v R ∧ Interlaces w u⁻¹ v⁻¹ R :=
  ⟨(Interlaces.of_act e R).replace h.1 k.1 p,
    (Interlaces.of_act (show act w a⁻¹ = b⁻¹ by rw [Pentagon.act_inv,e]) R).replace h.2 k.2 p⟩

namespace Parallel
open scoped Classical
variable {ι : Type} {I : Finset ι} {u : ι → U} {A : ι → Finset Site}
  {t : Site → Region} {x : Site}

theorem occupied (g : Separated t)
    (d : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j))
    (h : ∀ i ∈ I, LocalEven ((A i).sup t) (u i)) {i : ι} (hi : i ∈ I) (p : x ∈ A i) :
    BothActions (over I u) (u i) (t x) := by
  have b := (on_one (fun i hi j hj e ↦ Prod.disjoint_iff.mpr (g.on_sets (d i hi j hj e))) h hi).both
    (h i hi)
  exact ⟨fun _ hx ↦ b.1 _ (localAlg_mono (Finset.le_sup p) hx),
    fun _ hx ↦ b.2 _ (localAlg_mono (Finset.le_sup p) hx)⟩

theorem unused (g : Separated t) (h : ∀ i ∈ I, LocalEven ((A i).sup t) (u i))
    (e : ¬ ∃ i, x ∈ A i) : BothActions (over I u) 1 (t x) := by
  have q : Disjoint (I.sup fun i ↦ (A i).sup t) (t x) :=
    Finset.disjoint_sup_left.mpr fun i _ ↦ Finset.disjoint_sup_left.mpr fun y hy ↦
      g y x (fun f ↦ e ⟨i,f ▸ hy⟩)
  refine Cut.AgreesOn.both ?_ (LocalEven.one _)
  intro X hx
  rw [(local_over h).fixes (Prod.disjoint_iff.mp q) hx,conjugate_one]

end Parallel
namespace Face
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}

namespace Setup
variable (L : Setup S q b C N) {x : Site}

theorem site_gate (size : vertexSize b r j m ≤ n) (z : Grid N → B) (l : Bond N)
    (hx : x ∈ arena n b (edgeMargin b (radius r j m)) l) :
    BothActions (L.secondGate z) (value (select L.gates z l)) (balanced f.cell D B x) := by
  have room := (vertex_lengths size).2.1
  have a : b ≤ edgeMargin b (radius r j m) := Nat.le_add_right ..
  have m (l : Bond N) (_ : l ∈ bonds N) : LocalEven
      ((arena n b (edgeMargin b (radius r j m)) l).sup (balanced f.cell D B))
      (value (select L.gates z l)) := (L.open_gates _ _ _ _).2.1.local_value
  exact Parallel.occupied (balanced_geo _ _ _).separated
    (fun _ _ _ _ e ↦ arena_disjoint pn a room e) m (mem_bonds l) hx

theorem site_free (z : Grid N → B)
    (e : ¬ ∃ l : Bond N, x ∈ arena n b (edgeMargin b (radius r j m)) l) :
    BothActions (L.secondGate z) 1 (balanced f.cell D B x) := by
  have p (l : Bond N) (_ : l ∈ bonds N) : LocalEven
      ((arena n b (edgeMargin b (radius r j m)) l).sup (balanced f.cell D B))
      (value (select L.gates z l)) := (L.open_gates _ _ _ _).2.1.local_value
  exact Parallel.unused (balanced_geo _ _ _).separated p e

end Setup
end Face
end Onsiteability
