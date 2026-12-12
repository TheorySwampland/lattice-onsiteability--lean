import Onsiteability.ColumnAction

/-! # Column degrees under products, inverses and controlled conjugation -/

noncomputable section
namespace Onsiteability
open SignWord Density.Texture Cut
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J] {R S : Region}
  {p : Resolution R I} {K : J → Region} {u v w : U} {F H : I → U} {a b : I → J → F₂}

def Profile (p : Resolution R I) (K : J → Region) (u : U) (a : I → J → F₂) :=
  ∃ F, ColumnAction p K u F a

namespace Profile
theorem one (p : Resolution R I) (d : Disjoint (Finset.univ.sup K) R) : Profile p K 1 0 :=
  ⟨fun _ ↦ 1,d,fun _ ↦ BlockAction.trivial K,fun _ ↦ rfl⟩

theorem const (p : Resolution R I) (d : Disjoint (Finset.univ.sup K) R)
    {c : J → F₂} (h : BlockAction K u c) : Profile p K u (fun _ ↦ c) :=
  ⟨fun _ ↦ u,d,fun _ ↦ h,fun _ ↦ rfl⟩

theorem fixed (h : Profile p K u a) (i : I) : conjugate u (p.P i) = p.P i :=
  h.elim fun _ t ↦ t.fixed i

theorem mul (h : Profile p K u a) (t : Profile p K v b) : Profile p K (u*v) (a+b) := by
  obtain ⟨_,q⟩ := h
  obtain ⟨_,r⟩ := t
  exact ⟨_,q.mul r⟩

theorem inv (h : Profile p K u a) : Profile p K u⁻¹ a := by
  obtain ⟨_,q⟩ := h
  exact ⟨_,q.inv⟩

theorem turn (h : Profile p K u a) (y : I → I) (e : ∀ i, conjugate w (p.P (y i)) = p.P i)
    (m : IsEven w.val) (t : ∀ j, Normalizes w (K j)) :
    Profile p K (act w u) (a ∘ y) := by
  obtain ⟨_,q⟩ := h
  exact ⟨_,q.turn y e m t⟩

theorem by_action (h : Profile p K u a) (t : Profile p K v b) :
    Profile p K (act v u) a := by
  have z := (t.mul h).mul t.inv
  rw [add_right_comm,show b+b = 0 from funext fun i ↦ funext fun j ↦ bit_plus (b i j),zero_add] at z
  exact z

theorem paired (h : Profile p K u a) (t : Profile p K v a) : Profile p K (u*v⁻¹) 0 := by
  have z := h.mul t.inv
  rwa [show a+a = 0 from funext fun i ↦ funext fun j ↦ bit_plus (a i j)] at z

theorem list {ι : Type} (l : List ι) (f : ι → U) (a : ι → I → J → F₂)
    (d : Disjoint (Finset.univ.sup K) R) (h : ∀ i ∈ l, Profile p K (f i) (a i)) :
    Profile p K (l.map f).prod (l.map a).sum := by
  induction l with
  | nil => simpa using one p d
  | cons i l ih =>
    exact (h i (List.mem_cons_self ..)).mul (ih fun j t ↦ h j (List.mem_cons_of_mem _ t))

theorem neutral_mul (h : Profile p K u 0) (t : Profile p K v 0) : Profile p K (u*v) 0 := by
  simpa only [zero_add] using h.mul t

theorem neutral_list (d : Disjoint (Finset.univ.sup K) R)
    {l : List U} (h : ∀ v ∈ l, Profile p K v 0) : Profile p K l.prod 0 := by
  induction l with
  | nil => exact one p d
  | cons i l ih =>
    exact (h i (List.mem_cons_self ..)).neutral_mul (ih fun j t ↦ h j (List.mem_cons_of_mem _ t))

end Profile

end Onsiteability
