import Onsiteability.DiskPacking
import Onsiteability.PatchCone

/-! # Conjugate the gates individually without changing cutoffs or schedules -/

noncomputable section
namespace Onsiteability

def recodeGate (w : U) (g : Gate) : Gate := ⟨g.support,act w g.op⟩

def recodeCircuit (w : U) (C : Circuit) : Circuit := C.map (List.map (recodeGate w))

@[simp] theorem recode_length (w : U) (C : Circuit) : (recodeCircuit w C).length = C.length :=
  List.length_map _

theorem recode_cutoff (w : U) (D : Finset Site) (C : Circuit) :
    cutoff D (recodeCircuit w C) = recodeCircuit w (cutoff D C) := by
  simp only [cutoff,recodeCircuit,List.map_map,Function.comp_def,List.filter_map,recodeGate]
  rfl

theorem recode_layer (w : U) (l : Layer) :
    layerValue (l.map (recodeGate w)) = act w (layerValue l) := by
  induction l with
  | nil => simp [layerValue]
  | cons g l ih =>
    change act w g.op * layerValue (l.map (recodeGate w)) = act w (g.op * layerValue l)
    rw [ih,act_mul]

theorem recode_value (w : U) (C : Circuit) :
    value (recodeCircuit w C) = act w (value C) := by
  induction C with
  | nil => simp [recodeCircuit,value]
  | cons l C ih =>
    change layerValue (l.map (recodeGate w)) * value (recodeCircuit w C) = act w (layerValue l * value C)
    rw [ih,recode_layer,act_mul]

variable {w : U} {R S R' S' : Region} {u v : U} {n t : Site → Region}
  {A B : Finset Site} {C : Circuit} {L r : ℕ}

theorem ValidCircuit.recode (h : ValidCircuit n A L r C) (hw : BosonChange w)
    (sub : A ⊆ B) (hc : ∀ x ∈ A, Carries w (n x) (t x)) :
    ValidCircuit t B L r (recodeCircuit w C) := by
  refine ⟨by rw [recode_length]; exact h.1,?_⟩
  intro l hl
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  constructor
  · rw [List.pairwise_map]
    exact (h.2 _ hk).1
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    obtain ⟨e,p,s,y⟩ := (h.2 _ hk).2 a ha
    have m : a.support ⊆ A := Finset.coe_subset.mp p
    exact ⟨e,Finset.coe_subset.mpr (m.trans sub),s,
      hw.maps_even (Carries.aggregate (fun _ hi ↦ hc _ (m hi))) y⟩

theorem BosonChange.odd (h : BosonChange w) {X : Op} (hx : IsOdd X) :
    IsOdd (conjugate w X) := by
  obtain ⟨_,A,hw⟩ := h
  unfold IsOdd at *
  rw [conjugate_apply,map_mul,map_mul,map_star,hw.2,hx,mul_neg,neg_mul]

theorem EndpointPair.recode (h : EndpointPair R S u v) (hw : BosonChange w)
    (p : Carries w R R') (q : Carries w S S') :
    EndpointPair R' S' (act w u) (act w v) := by
  refine ⟨p _ h.1,q _ h.2.1,?_⟩
  rcases h.2.2 with ⟨x,y⟩|⟨x,y⟩
  · exact Or.inl ⟨hw.preserves_even x,hw.preserves_even y⟩
  · exact Or.inr ⟨hw.odd x,hw.odd y⟩

end Onsiteability
