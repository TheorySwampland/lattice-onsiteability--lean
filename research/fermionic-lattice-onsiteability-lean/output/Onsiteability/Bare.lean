import Onsiteability.After
import Onsiteability.Late

/-!
# Physical disk circuits without test ancillas

The bare circuit requirement is a separate strengthening. Both extension
conventions can reuse its interval data because there are no new modes.
-/

noncomputable section
namespace Onsiteability

namespace Collar

def unchanged {d : Cut} {D : Disk} {r : ℕ} (c : Cell) (h : d.Valid D r) : Collar d D r c where
  pad := d.pad
  add := ⊥
  valid := h
  net_eq := (sup_bot_eq _).symm
  geometric := fun i ↦ located_bot _
  disjoint := Finset.disjoint_sup_right.mpr fun _ _ ↦ disjoint_bot_right

end Collar

namespace Bare
variable {G B : Type} [Group G] [Group B] {e : Extension G B}

/-- No extra matrix register at any step of the test. -/
def Agrees (a : Restriction B) (D : Disk) (r : ℕ) (F : Family G) (s : Section e) : Prop :=
  (∀ i, a.cut.pad i = none) ∧ a.cut.Valid D r ∧ ∀ g,
    Implemented F.cell.net a.cut.inside 0 r (a.disk g) ∧
    ∀ X ∈ localAlg ((D.core r).sup F.cell.net),
      PlaneValue F (lift s g) X (conjugate (a.disk g) X)

def Vanishing (s : Section e) (F : Family G) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∀ D : Disk, D.Large r → ∃ a : Restriction B,
    Agrees a D r F s ∧ a.BoundaryValid D r F s ∧
    ∀ I : Arc, D.Long r I → ∃ i : IntervalChoice B, i.Valid a D r I F.cell

def Claim : Prop :=
  ∀ (G B : Type) [Group G] [Group B] [Finite G] [Finite B]
    (e : Extension G B) (_ : Central e) (s : Section e) (F : Family G),
      Admissible e F → (Vanishing s F ↔ StablyOnsite e F)

variable {s : Section e} {F : Family G} {D : Disk} {r : ℕ} {a : Restriction B}

theorem Agrees.net (h : Agrees a D r F s) : a.cut.net D r F.cell = F.cell.net := by
  funext x
  simp [Cut.net,h.1]

theorem Agrees.original (h : Agrees a D r F s) : a.Agrees D r F s := by
  refine ⟨h.2.1,fun g ↦ ⟨?_,(h.2.2 g).2⟩⟩
  obtain ⟨C,hc,he⟩ := (h.2.2 g).1
  rw [h.net,← he]
  exact diskQCA_of_circuit F.cell.geometric hc

theorem Vanishing.after (h : Vanishing s F) : After.Vanishing false s F := by
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r,hr,fun D hD ↦ ?_⟩
  obtain ⟨a,ha,hb,hi⟩ := h D hD
  let p := Collar.unchanged F.cell ha.2.1
  let v : Site → G →* U := fun _ ↦ 1
  refine ⟨a,fun i _ e ↦ by simp [ha.1] at e,ha.original,fun g k ↦ ?_,
    p,v,fun _ _ ↦ ⟨fun _ ↦ LocalEven.one _,(parity_bosonic (by rfl)).symm⟩,
    fun g k ↦ (hb g k).2,?_⟩
  · obtain ⟨ht,hc,he⟩ := hb g k
    exact ⟨he ▸ hc.local_value,ht⟩
  · have he : After.extended s a p v = a := by
      have ht (l : List Site) (g : G) : onsiteProduct l v g = 1 := by
        induction l with
        | nil => rfl
        | cons i l ih =>
          change (1 : U) * onsiteProduct l v g = 1
          rw [ih,one_mul]
      simp only [After.extended,ht,mul_one]
      rfl
    rw [he]
    exact hi

theorem Vanishing.spectator (h : Vanishing s F) : Late.Vanishing s F := by
  obtain ⟨r,hr,h⟩ := h
  refine ⟨r,hr,fun D hD ↦ ?_⟩
  obtain ⟨a,ha,hb,hi⟩ := h D hD
  have hn : Late.initial a.cut D r F.cell = a.cut.net D r F.cell := by
    funext i
    rw [Late.initial,ha.net]
  refine ⟨a,⟨ha.2.1,fun g ↦ ?_⟩,fun g k ↦ ?_,hi⟩
  · rw [hn]
    exact ha.original.2 g
  · have he : Late.omegaBoundary a F.cell s g k = a.omegaBoundary D r F s g k := by
      rw [Late.omegaBoundary,Restriction.omegaBoundary,Cut.P,ha.net]
    rw [he]
    exact hb g k

end Bare
end Onsiteability
