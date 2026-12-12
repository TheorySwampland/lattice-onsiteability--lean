import Onsiteability.ScalarSectors

/-! # Finite plane schedules for an arbitrary selected set of density anchors -/

noncomputable section
namespace Onsiteability.Plaquette
open Density

variable {G B L I : Type} [Group G] [Group B] [MulAction B L] [Fintype I]
  {e : Extension G B} {s : Section e} {R T : Region} {p : Resolution R I} {x : I → Config L}
  {D : B → U} {V : G →* U} {A : B → U} {u : U} {f : Config L → Angle}
variable {d : ℕ} {M : Finset Point} {v : B → Density.Rule L Angle}
  {a b : B → B → Density.Rule L Angle} {c : B → B → B → Density.Rule L Angle}
variable {net : Site → Region} {S : Finset Site} {m k q r : ℕ}

theorem read_add (p : Resolution R I) (x : I → Config L) (f g : Config L → Angle) :
    readGate p x (fun y ↦ f y + g y) = readGate p x f * readGate p x g :=
  ((read_values p x f).mul (read_values p x g)).gate.symm

theorem read_neg (p : Resolution R I) (x : I → Config L) (f : Config L → Angle) :
    readGate p x (fun y ↦ -f y) = (readGate p x f)⁻¹ :=
  (read_values p x f).inv.gate.symm

theorem shift_injective {q : ℕ} (h : 0 < q) : Function.Injective (shift q) := by
  intro a b m
  have v : (q:ℤ) ≠ 0 := by omega
  exact Prod.ext (mul_left_cancel₀ v (congrArg Prod.fst m)) (mul_left_cancel₀ v (congrArg Prod.snd m))

theorem window_schedule (loc : Point → Site) (inj : Function.Injective loc)
    (u : Point → Config L → Angle)
    (place : ∀ z ∈ M, window 0 r (loc z) ⊆ S)
    (locality : ∀ z ∈ M, LocalEven ((window 0 r (loc z)).sup net) (readGate p x (u z))) :
    Implemented net S 0 (coloringBound r) (readGate p x (fun y ↦ ∑ z ∈ M, u z y)) := by
  let key := fun z : M ↦ wrap (2*r+1) (loc z.val)
  let gates := fun z : M ↦ (⟨window 0 r (loc z.val),readGate p x (u z.val)⟩ : Gate)
  refine ⟨schedule (box r) key gates,?_,?_⟩
  · apply schedule_valid _ _ _ (le_max_right _ _)
    · intro z
      refine ⟨window_nonempty ..,Finset.coe_subset.mpr (place _ z.property),?_,locality _ z.property⟩
      intro i hi j hj
      obtain ⟨y,a,b⟩ := window_small 0 r (loc z.val) _ hi _ hj
      exact ⟨y,a.trans (le_max_left ..),b.trans (le_max_left ..)⟩
    intro i j h e
    apply window_disjoint (dvd_zero _) _ e
    rw [wrap_zero,wrap_zero]
    exact fun k ↦ h (Subtype.ext (inj k))
  apply Values.gate
  intro i
  dsimp only
  rw [← Finset.sum_coe_sort]
  exact schedule_eigen _ _ _ (fun _ ↦ wrap_mem (by omega : 0 < 2*r+1) _)
    (fun z ↦ read_values p x (u z.val) i)

end Onsiteability.Plaquette
