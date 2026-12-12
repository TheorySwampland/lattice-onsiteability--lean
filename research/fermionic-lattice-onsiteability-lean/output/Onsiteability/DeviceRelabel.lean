import Onsiteability.SlotPermutation
import Onsiteability.FaceTail

/-! # Transport through a relabeling of physical and ancillary devices -/

noncomputable section
namespace Onsiteability.Relabel
open scoped Classical

variable {x y z : Site} {u v : U} {i : ℕ} {a : Slot} {d : Device}

def slots (d : Device) (i : ℕ) : Finset Slot :=
  insert (i,d.levels) ((Finset.range d.modes).image (fun j ↦ (i,j)))

def Moves (u : U) (d : Device) (i : ℕ) (x y : Site) : Prop :=
  ∀ a ∈ slots d i, Sends u a x y

theorem Sends.inv (h : Sends u a x y) : Sends u⁻¹ a y x := by
  refine ⟨?_,fun j k ↦ ?_⟩
  · rw [← h.1,← conjugate_mul,inv_mul_cancel,conjugate_one]
  exact (congrArg (conjugate u⁻¹) (h.2 j k).symm).trans (by
    rw [← conjugate_mul,inv_mul_cancel,conjugate_one])

theorem Moves.inv (h : Moves u d i x y) : Moves u⁻¹ d i y x := fun _ m ↦ (h _ m).inv

theorem Moves.after (h : Moves u d i y z) (k : Moves v d i x y) :
    Moves (u*v) d i x z := fun _ m ↦ (h _ m).after (k _ m)

theorem Moves.creator (h : Moves u d i x y) {j : ℕ} (m : j < d.modes) :
    conjugate u (create (x,i,j)) = create (y,i,j) :=
  (h _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr m,rfl⟩))).1

theorem Moves.matrix (h : Moves u d i x y) :
    Spins u (i,d.levels) x y := (h _ (Finset.mem_insert_self ..)).2

theorem Moves.carries (h : Moves u d i x y) : Carries u (d.region x i) (d.region y i) := by
  have l : localAlg (d.region x i) ≤
      (localAlg (d.region y i)).comap (conjugate u).toStarAlgHom := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ (⟨a,ha,rfl⟩|⟨a,ha,j,k,rfl⟩)
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
      change conjugate u (create (x,i,j)) ∈ localAlg (d.region y i)
      rw [h.creator (Finset.mem_range.mp hj)]
      exact create_mem (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
    · obtain rfl := Finset.mem_singleton.mp ha
      exact (show conjugate u (spin (x,i,d.levels) j k) ∈ localAlg (d.region y i) from
        (congrArg (· ∈ localAlg (d.region y i)) (h.matrix j k)).mpr
          (spin_mem (Finset.mem_singleton_self _) _ _))
  exact fun _ hx ↦ l hx

theorem Moves.same (h : Moves u d i x y) (q : Moves v d i x y) :
    Cut.AgreesOn u v (d.region x i) := by
  let E := StarAlgHom.equalizer (conjugate u).toStarAlgHom (conjugate v).toStarAlgHom
  have l : localAlg (d.region x i) ≤ E := by
    refine StarAlgebra.adjoin_le ?_
    rintro _ (⟨a,ha,rfl⟩|⟨a,ha,j,k,rfl⟩)
    · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
      exact (h.creator (Finset.mem_range.mp hj)).trans (q.creator (Finset.mem_range.mp hj)).symm
    · obtain rfl := Finset.mem_singleton.mp ha
      exact (h.matrix j k).trans (q.matrix j k).symm
  exact fun _ hx ↦ l hx

theorem Moves.mode (h : Moves u d i x y) {j : ℕ} (m : j < d.modes) :
    act u (modeParity (x,i,j)) = modeParity (y,i,j) := by
  apply Subtype.ext
  rw [act_val]
  change conjugate u (1 - occupied (x,i,j) - occupied (x,i,j)) = _
  rw [occupied,map_sub,map_sub,map_one,map_mul,map_star,h.creator m]
  rfl

theorem device_parity (d : Device) (i : ℕ) (x : Site) :
    regionParity (d.region x i) = ((Finset.range d.modes).toList.map
      (fun j ↦ modeParity (x,i,j))).prod := by
  let f : ℕ → Address := fun j ↦ (x,i,j)
  have hinj : Function.Injective f := fun _ _ e ↦ congrArg (fun a : Address ↦ a.2.2) e
  have p : (d.region x i).1.toList.Perm ((Finset.range d.modes).toList.map f) :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) ((Finset.nodup_toList _).map hinj)).mpr
      (fun _ ↦ by simp [Device.region,f])
  have q := (p.map modeParity).prod_eq' (List.pairwise_map.mpr (List.pairwise_of_forall modeParity_commute))
  rw [List.map_map] at q
  exact q

theorem Moves.parity (h : Moves u d i x y) :
    act u (regionParity (d.region x i)) = regionParity (d.region y i) := by
  rw [device_parity,device_parity]
  change MulAut.conj u _ = _
  rw [map_list_prod,List.map_map]
  exact congrArg List.prod (List.map_congr_left fun _ hj ↦
    h.mode (Finset.mem_range.mp (Finset.mem_toList.mp hj)))

end Onsiteability.Relabel
