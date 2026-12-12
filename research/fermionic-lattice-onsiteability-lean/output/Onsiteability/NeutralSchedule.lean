import Onsiteability.BackgroundSchedule

/-! # Uniform local implementation of any stationary zero-degree controlled operator -/

noncomputable section
namespace Onsiteability
open Density.Texture Cut Plaquette
open scoped Classical
variable {B J : Type} [Group B] [Fintype B] [Fintype J]
  {A S : Finset Site} {m n : Site → Region} {K : J → Region} {L r k : ℕ}
  {P : Resolution ((torus L).sup m) (torus L → B)}
  {F : (torus L → B) → U} {u v : U}
variable {y : J → Site}

def neutralCost (r k : ℕ) := coloringBound r + (1 + coloringBound k)

theorem Profile.neutral (h : Profile P K u 0)
    (a : LabelArray n m (torus L) P) (chart : BlockChart K n L k y)
    (pos : 0 < L) (col : 2*k+1 ∣ L) (per : 2*r+1 ∣ L)
    (loc : LocalEven (A.sup n) u) (sub : A ⊆ torus L)
    (t : Travels n (torus L) L r u) (s : S.Nonempty)
    (room : ∀ i ∈ A, window L (r+2*k) i ⊆ S) :
    NeutralOn P K n S L (neutralCost r k) u := by
  obtain ⟨F,h⟩ := h
  let W := A.biUnion (window L r)
  have d (i) (hi : i ∈ A) : window L r i ⊆ W := fun _ h ↦ Finset.mem_biUnion.mpr ⟨i,hi,h⟩
  have x : W ⊆ S := Finset.biUnion_subset.mpr fun i hi ↦
    (window_mono (Nat.le_add_right ..) _ _).trans (room i hi)
  have c := a.reset_schedule h pos loc t per d
  have v : LocalEven (W.sup n) (F 1) := by
    obtain ⟨C,j,z⟩ := c.implemented
    have l : A ⊆ W := fun i hi ↦ d i hi (window_self (sub hi) _)
    have f := j.local_value.inv.mul (loc.mono (Finset.sup_mono l))
    rwa [z,mul_inv_rev,inv_inv,inv_mul_cancel_right] at f
  have close (i) (hi : i ∈ W) : window L (2*k) i ⊆ S := by
    obtain ⟨j,m,k'⟩ := Finset.mem_biUnion.mp hi
    intro z hz
    exact room _ m (((near_of_window k').chain (near_of_window hz)).window_mem
      (window_subset pos _ _ hz))
  have q := (c.enlarge x).mul (chart.background h.sep pos col a.geo.separated (h.physical 1)
    v s close)
  rwa [inv_mul_cancel_right] at q

theorem Profile.entire (h : Profile P K u 0)
    (a : LabelArray n m (torus L) P) (chart : BlockChart K n L k y)
    (pos : 0 < L) (col : 2*k+1 ∣ L) (per : 2*r+1 ∣ L)
    (q : Mobile n (torus L) L r u) :
    NeutralOn P K n (torus L) L (neutralCost r k) u :=
  h.neutral a chart pos col per q.localEven (Finset.Subset.refl _) q.forward
    ⟨_,wrap_mem pos 0⟩ (fun i _ ↦ window_subset pos _ i)

end Onsiteability
