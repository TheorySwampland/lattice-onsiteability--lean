import Onsiteability.PatternField

/-! # The genuine reference on any retained set and its action on register assignments -/

noncomputable section
namespace Onsiteability
open Density Plaquette
open scoped Classical

variable {G B : Type} [Group G] [Group B] [Fintype B] {e : Extension G B} {s : Section e}
  {T A : Finset Site} {net : Site → Region} {u : Site → G →* U} {Y : G → U}
  {p : ∀ i, Resolution (net i) B} {V : G →* U}

structure Registers (e : Extension G B) (net : Site → Region) (T : Finset Site)
    (p : ∀ i, Resolution (net i) B) (u : Site → G →* U) (Y : G → U) : Prop where
  sep : Separated net
  sites : ∀ i ∈ T, Onsite e (net i) (u i)
  product : ∀ g, Y g = onsiteProduct T.toList u g
  move : ∀ (g : G) (i : Site), i ∈ T → ∀ x : B,
    conjugate (Y g) ((p i).P x) = (p i).P (e.rightHom g * x)

namespace Registers
variable (h : Registers e net T p u Y)
include h

theorem select (a : A ⊆ T) :
    ∃ V : G →* U, Onsite e (A.sup net) V ∧
      (∀ g, Implemented net A 0 1 (V g)) ∧
      (∀ g, Cut.AgreesOn (V g) (Y g) (A.sup net)) ∧
      ∀ g, V g = onsiteProduct A.toList u g := by
  obtain ⟨W,w,t⟩ := assemble_finset (S := A) (fun i _ j _ ↦ h.sep i j)
    (fun i hi ↦ h.sites i (a hi))
  refine ⟨W,w,fun g ↦ ?_,fun g ↦ ?_,t⟩
  · rw [t]
    exact single_site_layer (fun x ↦ u x g) (Finset.nodup_toList _) (fun _ ↦ Finset.mem_toList.mp)
      (fun i hi ↦ (h.sites i (a (Finset.mem_toList.mp hi))).1 g)
  · rw [t,h.product]
    refine Cut.AgreesOn.aggregate fun i hi X hx ↦ ?_
    rw [onsiteProduct_exact h.sep (fun _ m ↦ h.sites _ (a (Finset.mem_toList.mp m)))
      (Finset.nodup_toList _) (Finset.mem_toList.mpr hi) g hx,
      onsiteProduct_exact h.sep (fun _ m ↦ h.sites _ (Finset.mem_toList.mp m))
      (Finset.nodup_toList _) (Finset.mem_toList.mpr (a hi)) g hx]

theorem cut_moves (s : Section e) (a : A ⊆ T)
    (b : ∀ g, Cut.AgreesOn (V g) (Y g) (A.sup net)) (g : B) (i : A) (x : B) :
    conjugate ((V ∘ lift s) g) ((p i).P x) = (p i).P (g*x) := by
  rw [Function.comp_apply,b _ _ (localAlg_mono (Finset.le_sup i.property) ((p i).mem x)),
    h.move _ _ (a i.property)]
  simp

theorem retained (s : Section e) (a : A ⊆ T) (o : A) (n d : ℕ) :
    ∃ (V : G →* U) (P : Resolution (A.sup net) (A → B)),
      Onsite e (A.sup net) V ∧ (∀ g, Implemented net A 0 1 (V g)) ∧
      (∀ g, Cut.AgreesOn (V g) (Y g) (A.sup net)) ∧ IsPattern p P ∧
      ReadsInside P (fine o (2*n)) net A (2*n) 0 ∧ Shifts P (fine o (2*n)) (V ∘ lift s) ∧
      ReadsInside P (fun x ↦ Face.coarse d (fine o (2*n) x)) net A (2*n*d) (2*n*d) ∧
      Shifts P (fun x ↦ Face.coarse d (fine o (2*n) x)) (V ∘ lift s) := by
  obtain ⟨V,v,c,b,_⟩ := h.select a
  obtain ⟨P,r⟩ := pattern_readout p A h.sep
  exact ⟨V,P,v,c,b,r,r.fine_test o (fun _ _ ↦ le_rfl) _,r.fine_shifts o (h.cut_moves s a b) _,
    r.coarse_test o (fun _ _ ↦ le_rfl) n d,r.coarse_shifts o (h.cut_moves s a b) _ _⟩

end Registers

end Onsiteability
