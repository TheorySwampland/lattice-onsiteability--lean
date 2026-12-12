import Onsiteability.FourLabels

/-!
# Unwrap a local circuit and place identical gates in another torus

Supports and operators are transported together. The ordering and
the scalar of the circuit value are preserved.
-/

noncomputable section
namespace Onsiteability

def moveGate (f : Site → Site) (w : U) (g : Gate) : Gate :=
  ⟨g.support.image f,act w g.op⟩

def moveCircuit (f : Site → Site) (w : U) (C : Circuit) : Circuit :=
  C.map (List.map (moveGate f w))

@[simp] theorem move_length (f : Site → Site) (w : U) (C : Circuit) :
    (moveCircuit f w C).length = C.length := List.length_map _

theorem move_value (f : Site → Site) (w : U) (C : Circuit) :
    value (moveCircuit f w C) = act w (value C) := by
  change _ = MulAut.conj w (C.map layerValue).prod
  rw [map_list_prod,value,moveCircuit,List.map_map,List.map_map]
  apply congrArg List.prod
  refine List.map_congr_left fun l _ ↦ ?_
  change layerValue (l.map (moveGate f w)) = MulAut.conj w (l.map Gate.op).prod
  rw [map_list_prod,layerValue,List.map_map,List.map_map]
  rfl

variable {f : Site → Site} {t m : Site → Region} {L a r : ℕ} {w : U} {C : Circuit}
  {A : Finset Site}

theorem ValidCircuit.unroll (h : ValidCircuit t A L r C) (sub : A ⊆ box a)
    (room : 2*(a+r) < L) : ValidCircuit t A 0 r C := by
  refine ⟨h.1,fun l hl ↦ ⟨(h.2 l hl).1,fun g hg ↦ ?_⟩⟩
  obtain ⟨e,p,v,b⟩ := (h.2 l hl).2 g hg
  have m := (Finset.coe_subset.mp p).trans sub
  refine ⟨e,p,fun i hi j hj ↦ ⟨0,?_⟩,b⟩
  rw [show shift 0 0 = 0 by simp [shift],add_zero]
  exact close_of_near_box (m hi) (box_subset (by omega : 2*a < L) (m hj))
    (v i hi j hj) room

theorem ValidCircuit.relocate (h : ValidCircuit t A 0 r C)
    (inj : Set.InjOn f A) (loc : ∀ x ∈ A, Reindexes w (t x) (m (f x))) (e : IsEven w.val)
    (g : Separated t) (p : Separated m) (near : ∀ x y, close r x y → Near L r (f x) (f y)) :
    ValidCircuit m (A.image f) L r (moveCircuit f w C) := by
  refine ⟨by rw [move_length]; exact h.1,fun l hl ↦ ?_⟩
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  have v := h.2 k hk
  constructor
  · rw [List.pairwise_map]
    refine v.1.imp_of_mem fun {a b} ha hb d ↦ Finset.disjoint_left.mpr fun z az bz ↦ ?_
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp az
    obtain ⟨y,hy,q⟩ := Finset.mem_image.mp bz
    have eq := inj ((v.2 b hb).2.1 hy) ((v.2 a ha).2.1 hx) q
    exact Finset.disjoint_left.mp d hx (eq ▸ hy)
  intro y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
  obtain ⟨z,b,q,t'⟩ := v.2 u hu
  have a := Finset.coe_subset.mp b
  refine ⟨z.image _,Finset.coe_subset.mpr (Finset.image_mono f a),?_,
    (Reindexes.aggregate (fun x hx ↦ loc x (a hx)) e g p (inj.mono b)).maps t'⟩
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨l,c⟩ := q x hx y hy
  rw [show shift 0 l = 0 by simp [shift],add_zero] at c
  exact near x y c

end Onsiteability
