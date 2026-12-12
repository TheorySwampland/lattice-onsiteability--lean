import Onsiteability.GradeProfile

/-! # Gatewise control of the zero-degree subgroup survives physical cutoffs -/

noncomputable section
namespace Onsiteability
open SignWord Density.Texture Cut
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {R S : Region}
  {p : Resolution R I} {K : J → Region} {u v w : U} {F H : I → U} {a b : I → J → F₂}
variable {C D : Circuit} {n : Site → Region} {A : Finset Site} {L k r : ℕ}

def Neutral (p : Resolution R I) (K : J → Region) (C : Circuit) :=
  ∀ l ∈ C, ∀ g ∈ l, Profile p K g.op 0

namespace Neutral

theorem append (c : Neutral p K C) (d : Neutral p K D) : Neutral p K (C++D) := by
  intro l hl
  exact (List.mem_append.mp hl).elim (c l) (d l)

theorem cut (c : Neutral p K C) (T : Finset Site) : Neutral p K (cutoff T C) := by
  intro l hl g hg
  obtain ⟨f,t,rfl⟩ := List.mem_map.mp hl
  exact c f t g (List.mem_filter.mp hg).1

theorem product (c : Neutral p K C) (e : Disjoint (Finset.univ.sup K) R) :
    Profile p K (value C) 0 := by
  apply Profile.neutral_list e
  intro u hu
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hu
  apply Profile.neutral_list e
  intro v hv
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hv
  exact c l hl g hg

theorem scheduled {ι κ : Type} [Fintype ι] [DecidableEq κ] (keys : Finset κ)
    (key : ι → κ) (g : ι → Gate) (a : ∀ i, Profile p K (g i).op 0) :
    Neutral p K (schedule keys key g) := by
  intro l hl t ht
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hl
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
  exact a i

end Neutral

def NeutralOn (p : Resolution R I) (K : J → Region) (n : Site → Region)
    (A : Finset Site) (L k : ℕ) (u : U) :=
  ∃ C, ValidCircuit n A L k C ∧ Neutral p K C ∧ value C = u

namespace NeutralOn

theorem implemented (h : NeutralOn p K n A L k u) : Implemented n A L k u := by
  obtain ⟨C,c,_,y⟩ := h
  exact ⟨C,c,y⟩

theorem mul (h : NeutralOn p K n A L k u) (t : NeutralOn p K n A L r v) :
    NeutralOn p K n A L (k+r) (u*v) := by
  obtain ⟨C,c,e,y⟩ := h
  obtain ⟨D,d,f,z⟩ := t
  exact ⟨_,c.chain d,e.append f,by rw [value_append,y,z]⟩

theorem enlarge (h : NeutralOn p K n A L k u) {T : Finset Site} (a : A ⊆ T) :
    NeutralOn p K n T L k u := by
  obtain ⟨C,c,e,y⟩ := h
  exact ⟨C,c.enlarge (Finset.coe_subset.mpr a),e,y⟩

end NeutralOn

end Onsiteability
