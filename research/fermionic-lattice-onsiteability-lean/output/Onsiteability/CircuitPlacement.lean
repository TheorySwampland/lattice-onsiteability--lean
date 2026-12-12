import Onsiteability.FrameLayout

/-! # Place a circuit expressed in local coordinates on the physical torus -/

noncomputable section
namespace Onsiteability
open scoped Classical

def pushGate (f : Site → Site) (g : Gate) : Gate := ⟨g.support.image f,g.op⟩
def pushCircuit (f : Site → Site) (C : Circuit) := C.map (List.map (pushGate f))

@[simp] theorem push_length (f : Site → Site) (C : Circuit) :
    (pushCircuit f C).length = C.length := List.length_map _

theorem push_value (f : Site → Site) (C : Circuit) : value (pushCircuit f C) = value C := by
  simp only [value,pushCircuit,layerValue,List.map_map,Function.comp_def,pushGate]
  rfl

variable {f : Site → Site} {t m : Site → Region} {A : Finset Site} {C : Circuit} {L r : ℕ}

theorem ValidCircuit.place (h : ValidCircuit t A 0 r C) (inj : Set.InjOn f A)
    (loc : ∀ x ∈ A, t x ≤ m (f x)) (near : ∀ x y, close r x y → Near L r (f x) (f y)) :
    ValidCircuit m (A.image f) L r (pushCircuit f C) := by
  refine ⟨by rw [push_length]; exact h.1,fun l hl ↦ ?_⟩
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  have v := h.2 k hk
  constructor
  · rw [List.pairwise_map]
    refine v.1.imp_of_mem fun {a b} ha hb d ↦ Finset.disjoint_left.mpr fun z az bz ↦ ?_
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp az
    obtain ⟨y,hy,e⟩ := Finset.mem_image.mp bz
    have eq := inj ((v.2 b hb).2.1 hy) ((v.2 a ha).2.1 hx) e
    exact Finset.disjoint_left.mp d hx (eq ▸ hy)
  intro g hg
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  obtain ⟨e,p,b,q⟩ := v.2 u hu
  have a := Finset.coe_subset.mp p
  refine ⟨e.image _,Finset.coe_subset.mpr (Finset.image_mono f a),?_,q.mono ?_⟩
  · intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨z,c⟩ := b x hx y hy
    rw [show shift 0 z = 0 by simp [shift],add_zero] at c
    exact near x y c
  · change u.support.sup t ≤ (u.support.image f).sup m
    rw [Finset.sup_image]
    exact Finset.sup_mono_fun fun x hx ↦ loc x (a hx)

end Onsiteability
