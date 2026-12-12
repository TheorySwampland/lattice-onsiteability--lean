import Onsiteability.UniformEdge

/-!
# Copy one honest graded regular representation to every site

The action and its invariant reference are transported together.
Any relabeling with the prescribed action on the generators gives
the same site representation, independently of the ambient volume.
-/

noncomputable section
namespace Onsiteability

theorem Relabel.single_device (d : Device) (i : ℕ) (x y : Site) :
    ∃ w, IsEven w.val ∧ Moves w d i x y := by
  let A : Finset Site := {x,y}
  let a : ↥A := ⟨x,by simp [A]⟩
  let b : ↥A := ⟨y,by simp [A]⟩
  obtain ⟨w,u,p⟩ := per_slot (slots d i) (Equiv.swap a b)
  refine ⟨w,u.2,fun l hl ↦ ?_⟩
  have q := p l hl a
  rw [Equiv.swap_apply_left] at q
  exact q

namespace Face
open Relabel

variable {G B : Type} [Group G] [Group B] {e : Extension G B}

def RegularCopy (e : Extension G B) (q : Site → G →* U) : Prop :=
  (∀ x, Onsite e (RegularNet.slot B 2 x) (q x) ∧ Reference e (RegularNet.slot B 2 x) (q x)) ∧
  ∀ x y w, Moves w (regularDevice B) 2 x y → ∀ g, act w (q x g) = q y g

theorem regular_copy [Finite B] (s : Section e) (he : Central e) :
    ∃ q, RegularCopy e q := by
  obtain ⟨v,h,r,_⟩ := RegularNet.single s he 2 0
  choose W a b using single_device (regularDevice B) 2 0
  have c (x) : Reindexes (W x) (RegularNet.slot B 2 0) (RegularNet.slot B 2 x) := by
    rw [RegularNet.asDevice,RegularNet.asDevice]
    exact (b x).reindexes (a x)
  refine ⟨fun x ↦ (MulAut.conj (W x)).toMonoidHom.comp v,
    fun x ↦ ⟨(c x).onsite h,(c x).reference r⟩,fun x y w m g ↦ ?_⟩
  change act w (act (W x) (v g)) = act (W y) (v g)
  rw [act_act]
  have l := (h.1 g).1
  rw [RegularNet.asDevice] at l
  exact Subtype.ext ((m.after (b x)).same (b y) _ l)

end Face
end Onsiteability
