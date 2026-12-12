import Onsiteability.Diagonal

/-!
# Scheduling a finite family of diagonal gates by colors

Each color uses disjoint supports. On a common input sector, all phases
add in every layer and across layers, with no commutation assumed between
gates of different colors away from that sector.
-/

noncomputable section
namespace Onsiteability

/-- The phase on a column or subspace. -/
def Eigen (u : U) (P : Op) (a : Angle) : Prop := u.val * P = scalar a * P

theorem Eigen.mul {u v : U} {P : Op} {a b : Angle} (h : Eigen u P a) (k : Eigen v P b) :
    Eigen (u*v) P (a+b) := by
  change u.val * v.val * P = _
  unfold Eigen at h k
  rw [mul_assoc, k, ← mul_assoc, (scalar_comm b _).symm.eq, mul_assoc,
    h, ← mul_assoc, ← scalar_add, add_comm]

theorem Eigen.prod {I : Type} (l : List I) {f : I → U} {P : Op} {a : I → Angle}
    (h : ∀ i, Eigen (f i) P (a i)) : Eigen (l.map f).prod P (l.map a).sum := by
  induction l with
  | nil =>
    change (1 : Op) * P = scalar 0 * P
    rw [scalar_zero]
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons]
    exact (h i).mul ih

variable {I K : Type} [Fintype I] [DecidableEq K]
  (keys : Finset K) (key : I → K) (gates : I → Gate)

/-- One layer per available color. -/
def schedule : Circuit :=
  keys.toList.map fun k ↦ ((Finset.univ.filter (fun i ↦ key i = k)).toList.map gates)

theorem schedule_valid {net : Site → Region} {arena : Set Site} {L r : ℕ}
    (hb : keys.card ≤ r) (hg : ∀ i, (gates i).Valid net arena L r)
    (hd : ∀ i j, i ≠ j → key i = key j → Disjoint (gates i).support (gates j).support) :
    ValidCircuit net arena L r (schedule keys key gates) := by
  refine ⟨by simpa [schedule] using hb, fun l hl ↦ ?_⟩
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hl
  constructor
  · apply List.pairwise_map.mpr
    refine (List.nodup_iff_pairwise_ne.mp (Finset.nodup_toList _)).imp_of_mem
      (fun {i j} hi hj hn ↦ hd i j hn ?_)
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2.trans
      (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2.symm
  · intro g hg'
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg'
    exact hg i

theorem schedule_eigen (hk : ∀ i, key i ∈ keys)
    {P : Op} {a : I → Angle} (h : ∀ i, Eigen (gates i).op P (a i)) :
    Eigen (value (schedule keys key gates)) P (∑ i, a i) := by
  let fiber := fun k ↦ Finset.univ.filter fun i ↦ key i = k
  have he (k : K) :
      Eigen (layerValue ((fiber k).toList.map gates)) P (∑ i ∈ fiber k, a i) := by
    rw [layerValue, List.map_map, ← Finset.sum_map_toList]
    exact Eigen.prod _ (f := Gate.op ∘ gates) h
  have hs := Eigen.prod keys.toList
    (f := fun k ↦ layerValue ((fiber k).toList.map gates))
    (a := fun k ↦ ∑ i ∈ fiber k, a i) he
  rw [Finset.sum_map_toList] at hs
  have ha : ∑ k ∈ keys, ∑ i ∈ fiber k, a i = ∑ i, a i :=
    Finset.sum_fiberwise_of_maps_to (g := key) (fun i _ ↦ hk i) _
  rw [ha] at hs
  rw [value, schedule, List.map_map]
  exact hs

end Onsiteability
