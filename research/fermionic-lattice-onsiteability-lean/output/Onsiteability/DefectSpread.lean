import Onsiteability.SpreadProduct
import Onsiteability.After

/-! # Propagation of a multiplication defect from the actual disk maps -/

namespace Onsiteability
variable {n : Site → Region} {A : Finset Site} {u v : U} {j k r : ℕ}

structure Bidirectional (n : Site → Region) (A : Finset Site) (m : ℕ) (u : U) : Prop where
  localEven : LocalEven (A.sup n) u
  forward : Spreads n A m u
  backward : Spreads n A m u⁻¹

theorem DiskQCA.both (hu : DiskQCA n A r u) : Bidirectional n A (r*r) u :=
  ⟨hu.1.localEven,hu.2.1,hu.2.2⟩

theorem Bidirectional.inv (h : Bidirectional n A j u) : Bidirectional n A j u⁻¹ :=
  ⟨h.localEven.inv,h.backward,by rw [inv_inv]; exact h.forward⟩

theorem Bidirectional.mul (h : Bidirectional n A j u) (t : Bidirectional n A k v)
    (g : Geometric n) : Bidirectional n A (j+k) (u*v) := by
  refine ⟨h.localEven.mul t.localEven,?_,?_⟩
  · rw [add_comm]
    exact h.forward.compose t.forward g h.localEven t.localEven
  · rw [mul_inv_rev]
    exact t.backward.compose h.backward g t.localEven.inv h.localEven.inv

theorem Geometric.located_sup_single (g : Geometric n) (x : Site) : Located (close 0 x) (n x) := by
  have t : close 0 x x := by simp [close]
  exact ⟨fun _ hx ↦ ((g x).1 _ hx).symm ▸ t,fun _ hx ↦ ((g x).2 _ hx).symm ▸ t⟩

theorem Bidirectional.identity (g : Geometric n) : Bidirectional n A 0 1 := by
  have e : Spreads n A 0 1 := by
    intro x _ X hx
    rw [conjugate_one]
    exact ⟨n x,g.located_sup_single x,hx⟩
  exact ⟨LocalEven.one _,e,by rwa [inv_one]⟩

theorem Bidirectional.parity (g : Geometric n) (A : Finset Site) (b : Bit) :
    Bidirectional n A 0 (parityPower (regionParity (A.sup n)) b) := by
  have e : Spreads n A 0 (regionParity (A.sup n)) := by
    intro x h X hx
    rw [regionParity_conjugate (localAlg_mono (Finset.le_sup h) hx)]
    exact ⟨n x,g.located_sup_single x,Cut.graded_local _ X hx⟩
  rcases bit_cases b with rfl|rfl
  · rw [parityPower_one]
    exact identity g
  · rw [parityPower_odd]
    exact ⟨regionParity_local _,e,by rw [inv_eq_of_mul_eq_one_right (regionParity_square _)]; exact e⟩

namespace Restriction
variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {D : Disk} {a : Restriction B} {F : Family G}

theorem Agrees.defect_range (h : a.Agrees D r F s) (x y : B) :
    Bidirectional (a.cut.net D r F.cell) a.cut.inside (3*(r*r)) (a.omegaBoundary D r F s x y) := by
  have g := a.cut.geometric F.cell D r
  have p := Bidirectional.parity g a.cut.inside (omega s x y)
  have m := ((h.2 x).1.both.mul (h.2 y).1.both g).mul (p.mul (h.2 (x*y)).1.both g).inv g
  rw [show 3*(r*r) = r*r + r*r + (0+r*r) by omega]
  exact m

theorem Agrees.defect_circuits (h : a.Agrees D r F s) (hd : D.Large r)
    (hi : After.Initial a D r F s) :
    ∃ cs : B → B → Circuit, ∀ x y, (cs x y).length = 4 ∧
      ValidCircuit (a.cut.net D r F.cell ⊔ RegularNet.partialNet B (innerBand D r))
        (a.cut.belt D (r+6)) 0 (beltBound r) (cs x y) ∧
      value (cs x y) = a.omegaBoundary D r F s x y := by
  have t : 3*(r*r) ≤ 6*(r+1)^2 := by nlinarith
  have sub : a.cut.belt D r ⊆ a.cut.inside := Finset.inter_subset_left
  choose cs hcs using fun x y ↦ Cut.normal_form B hd h.1 (hi x y).1 t
    ((h.defect_range x y).forward.shrink sub) ((h.defect_range x y).backward.shrink sub) (hi x y).2
  exact ⟨cs,hcs⟩

end Restriction
end Onsiteability
