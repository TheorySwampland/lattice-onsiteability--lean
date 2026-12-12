import Onsiteability.Cone
import Onsiteability.Periodic
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Extending exact local values to the quasi-local algebra

The volume sequence consists of positive multiples of the input period.
All its inner automorphisms are isometries. Eventual equality on a dense
local star algebra therefore gives a unique norm limit on every observable.
This is a proof device. The disk tests still use exact equality on local inputs.
-/

noncomputable section
namespace Onsiteability

open Filter Topology

theorem local_approx {net : Site → Region} {X : Op} (hX : X ∈ quasiLocal net)
    {ε : ℝ} (hε : 0 < ε) : ∃ Y, LocalIn net Set.univ Y ∧ dist X Y < ε := by
  change X ∈ closure ((StarAlgebra.adjoin ℂ {Y | LocalIn net Set.univ Y} :
    StarSubalgebra ℂ Op) : Set Op) at hX
  obtain ⟨Y, hY, hd⟩ := Metric.mem_closure_iff.mp hX ε hε
  refine ⟨Y, ?_, hd⟩
  change Y ∈ StarAlgebra.adjoin ℂ {Y | LocalIn net Set.univ Y} at hY
  clear hd
  induction hY using StarAlgebra.adjoin_induction with
  | mem y hy => exact hy
  | algebraMap z => exact ⟨∅, Set.subset_univ _, (localAlg _).algebraMap_mem z⟩
  | star x _ hx =>
    obtain ⟨S, hS, h⟩ := hx
    exact ⟨S, hS, star_mem h⟩
  | add x y _ _ hx hy =>
    obtain ⟨S, _, hs⟩ := hx
    obtain ⟨T, _, ht⟩ := hy
    exact ⟨S ∪ T, Set.subset_univ _, add_mem
      (localAlg_mono (Finset.sup_mono Finset.subset_union_left) hs)
      (localAlg_mono (Finset.sup_mono Finset.subset_union_right) ht)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨S, _, hs⟩ := hx
    obtain ⟨T, _, ht⟩ := hy
    exact ⟨S ∪ T, Set.subset_univ _, mul_mem
      (localAlg_mono (Finset.sup_mono Finset.subset_union_left) hs)
      (localAlg_mono (Finset.sup_mono Finset.subset_union_right) ht)⟩

theorem op_isometry (f : Op ≃⋆ₐ[ℂ] Op) : Isometry f :=
  NonUnitalStarAlgHom.isometry f.toStarAlgHom f.injective

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {F : Family G}

/-- A cofinal sequence of all compatible volumes. -/
def size (F : Family G) (n : ℕ) : ℕ := F.cell.q * (n+1)

/-- The finite action on the common Hilbert representation along `size`. -/
def trial (F : Family G) (g : G) (n : ℕ) : Op ≃⋆ₐ[ℂ] Op :=
  conjugate (F.op (size F n) g)

omit [Group G] in
theorem size_large (F : Family G) {n N : ℕ} (hn : N ≤ n) :
    Compatible F.cell.q N (size F n) :=
  ⟨Nat.mul_pos F.cell.positive (Nat.succ_pos n),
    hn.trans ((Nat.le_succ n).trans (Nat.le_mul_of_pos_left _ F.cell.positive)), dvd_mul_right _ _⟩

omit [Group G] in
theorem PlaneValue.tendsto {g : G} {X Y : Op} (h : PlaneValue F g X Y) :
    Tendsto (fun n ↦ trial F g n X) atTop (𝓝 Y) := by
  obtain ⟨N, hN⟩ := h
  exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N, fun n hn ↦
    (hN _ (size_large F hn)).symm⟩)

/-- Totality only on finite inputs. The proof for periodic circuits is separate. -/
def LocalTail (F : Family G) : Prop :=
  ∀ g X, LocalIn F.cell.net Set.univ X → ∃ Y, PlaneValue F g X Y

omit [Group G] in
theorem LocalTail.cauchy (h : LocalTail F) (g : G) {X : Op}
    (hX : X ∈ quasiLocal F.cell.net) : CauchySeq (fun n ↦ trial F g n X) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨Y, hY, hd⟩ := local_approx hX (half_pos he)
  obtain ⟨Z, N, hZ⟩ := h g Y hY
  have distZ (n) (hn : N ≤ n) : dist (trial F g n X) Z = dist X Y := by
    have hz : trial F g n Y = Z := hZ _ (size_large F hn)
    rw [← hz, (op_isometry _).dist_eq]
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  refine lt_of_le_of_lt (dist_triangle _ Z _) ?_
  rw [distZ _ hm, dist_comm Z, distZ _ hn]
  exact lt_of_lt_of_eq (add_lt_add hd hd) (add_halves ε)

theorem LocalTail.limit (h : LocalTail F) (hf : Admissible e F) (g : G)
    (X : quasiLocal F.cell.net) :
    ∃ Y : quasiLocal F.cell.net, Tendsto (fun n ↦ trial F g n X.val) atTop (𝓝 Y.val) := by
  obtain ⟨Y, hY⟩ := cauchySeq_tendsto_of_complete (h.cauchy g X.property)
  refine ⟨⟨Y, ?_⟩, hY⟩
  obtain ⟨N, r, hv⟩ := hf
  refine (StarSubalgebra.isClosed_topologicalClosure _).mem_of_tendsto hY
    (eventually_atTop.2 ⟨N, ?_⟩)
  intro n hn
  have hu := ((hv _ (size_large F hn)).1 g).2.local_value
  have hm : (F.op (size F n) g).val ∈ quasiLocal F.cell.net :=
    LocalIn.quasi (S := Set.univ) ⟨torus _, Set.subset_univ _, hu.1⟩
  rw [trial, conjugate_apply]
  exact mul_mem (mul_mem hm X.property) (star_mem hm)

omit [Group G] in
theorem trial_vary {g : G} {X : ℕ → Op} {Y Z : Op}
    (hx : Tendsto X atTop (𝓝 Y))
    (hy : Tendsto (fun n ↦ trial F g n Y) atTop (𝓝 Z)) :
    Tendsto (fun n ↦ trial F g n (X n)) atTop (𝓝 Z) := by
  apply Metric.tendsto_atTop.2
  intro ε he
  obtain ⟨i, hi⟩ := Metric.tendsto_atTop.1 hx (ε/2) (half_pos he)
  obtain ⟨j, hj⟩ := Metric.tendsto_atTop.1 hy (ε/2) (half_pos he)
  refine ⟨max i j, fun n hn ↦ ?_⟩
  obtain ⟨h1,h2⟩ := max_le_iff.mp hn
  refine lt_of_le_of_lt (dist_triangle _ (trial F g n Y) _) ?_
  rw [(op_isometry _).dist_eq]
  exact lt_of_lt_of_eq (add_lt_add (hi _ h1) (hj _ h2)) (add_halves ε)

end Onsiteability
