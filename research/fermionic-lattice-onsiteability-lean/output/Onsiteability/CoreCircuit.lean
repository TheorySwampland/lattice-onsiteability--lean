import Onsiteability.CoreConjugacy

/-! # A concrete input circuit and the inner patch where the calculated disk is tested -/

noncomputable section
namespace Onsiteability

theorem single_site_layer {n : Site → Region} {A : Finset Site} {L : ℕ}
    {l : List Site} (u : Site → U) (d : l.Nodup) (a : ∀ x ∈ l, x ∈ A)
    (v : ∀ x ∈ l, LocalEven (n x) (u x)) :
    Implemented n A L 1 (l.map u).prod := by
  let g : Site → Gate := fun x ↦ ⟨{x},u x⟩
  refine ⟨[l.map g],⟨le_rfl,fun t ht ↦ ?_⟩,?_⟩
  · obtain rfl := List.mem_singleton.mp ht
    constructor
    · rw [List.pairwise_map]
      exact (List.nodup_iff_pairwise_ne.mp d).imp fun {x y} e ↦ by simp [g,e]
    intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    refine ⟨Finset.singleton_nonempty _,Finset.coe_subset.mpr (Finset.singleton_subset_iff.mpr
      (a _ hx)),fun i hi j hj ↦ ?_,?_⟩
    · rw [Finset.mem_singleton.mp hi,Finset.mem_singleton.mp hj]
      exact Near.refl ..
    simpa only [g,Finset.sup_singleton] using v x hx
  simp [value,layerValue,g,Function.comp_def]

namespace Blocking
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {L r j k : ℕ} {b : Blocking L} {f : Family G} {Y : B → U}
  {D : Disk} {v : Site → G →* U} {W : Circuit}

theorem input_circuit (hv : ∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x))
    (g : G) (hc : ValidCircuit f.cell.net (torus L) L k (f.volume L g)) :
    Implemented (b.net f.cell) (torus L) L (k+1) (f.op L g * b.product v g) := by
  have a := hc.grow (fun x _ ↦ b.le_net f.cell x)
  obtain ⟨C,t,y⟩ := single_site_layer (n := b.net f.cell) (A := torus L) (L := L)
    (fun x ↦ v x g) (Finset.nodup_toList b.anchor)
    (fun x hx ↦ b.block_subset_torus (Finset.mem_toList.mp hx) (b.rooted _ (Finset.mem_toList.mp hx)))
    (fun x hx ↦ ((hv x (Finset.mem_toList.mp hx)).1 g).mono
      (b.aux_le_net f.cell (Finset.mem_toList.mp hx)))
  exact ⟨_,a.chain t,by rw [value_append,y]; rfl⟩

theorem core_action (fit : FitsDisk D L r) (small : b.SmallBlocks r)
    (hv : ∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x))
    (hc : ∀ g, ValidCircuit f.cell.net (torus L) L k (f.volume L g))
    (hw : ValidCircuit (b.net f.cell) (torus L) L j W) (room : j+(k+1) ≤ r)
    (law : ∀ g X, X ∈ localAlg ((patch (b.inside D) (D.core (margin r)) (j*j)).sup
      (b.net f.cell)) → conjugate (Y g) X = conjugate (act (value W)
        (f.op L (lift s g) * b.product v (lift s g))) X)
    (g : B) (X : Op) (hx : X ∈ localAlg ((D.core (margin r)).sup (b.net f.cell))) :
    conjugate (act (value (cutoff (b.inside D) W))⁻¹ (Y g)) X =
      conjugate (f.op L (lift s g) * b.product v (lift s g)) X := by
  obtain ⟨C,t,y⟩ := input_circuit hv _ (hc (lift s g))
  rw [← y]
  exact core_conjugacy (b.net_geometric f.cell) fit (b.inside_subset D) (b.inside_contains fit small)
    hw t room (fun i hi ↦ by rw [y]; exact law g i hi) X hx

end Blocking
end Onsiteability
