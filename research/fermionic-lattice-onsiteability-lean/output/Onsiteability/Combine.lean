import Onsiteability.PackNetwork

/-!
# Adding the same onsite family on the two sides of a scalar relation

The fresh registers are disjoint across all old blocks. The local product
is a genuine representation and its global value is the ordered product
of the two old global values, with no projective ambiguity.
-/

noncomputable section
namespace Onsiteability.Pack

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {N m t : ℕ}
  {b : Blocking N} {c : Cell} {v w u : Site → G →* U}

theorem product_sitewise {l : List Site}
    (h : ∀ i ∈ l, ∀ g, u i g = v i g * w i g)
    (hc : ∀ i ∈ l, ∀ j ∈ l, ∀ g, Commute (w i g) (v j g)) (g : G) :
    onsiteProduct l u g = onsiteProduct l v g * onsiteProduct l w g := by
  induction l with
  | nil => exact (one_mul _).symm
  | cons i l ih =>
    have hh := ih (fun j hj ↦ h _ (List.mem_cons_of_mem i hj))
      (fun j hj k hk ↦ hc _ (List.mem_cons_of_mem i hj) _ (List.mem_cons_of_mem i hk))
    have ht : Commute (w i g) (onsiteProduct l v g) := by
      apply Commute.list_prod_right
      intro a ha
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ha
      exact hc _ (List.mem_cons_self ..) _ (List.mem_cons_of_mem i hj) _
    change u i g * onsiteProduct l u g = v i g * onsiteProduct l v g * (w i g * onsiteProduct l w g)
    rw [hh,h i (List.mem_cons_self ..),interchange ht]

theorem add_onsite {R : Site → Region}
    (hv : ∀ x ∈ b.anchor, Onsite e (R x) (v x))
    (hw : ∀ x, Onsite e (extra b m t x) (w x))
    (hd : ∀ x ∈ b.anchor, ∀ y, Disjoint (R x) (extra b m t y)) :
    ∃ u : Site → G →* U,
      (∀ x ∈ b.anchor, Onsite e (R x ⊔ extra b m t x) (u x) ∧
        (Reference e (R x) (v x) → Reference e (extra b m t x) (w x) →
          Reference e (R x ⊔ extra b m t x) (u x))) ∧
      ∀ g, b.product u g = b.product v g * b.product w g := by
  have hc (x) (hx : x ∈ b.anchor) (y) (g h) : Commute (v x g) (w y h) :=
    ((hv x hx).1 _).commute ((hw y).1 _) (Prod.disjoint_iff.mp (hd _ hx _))
  let u (x) := if hx : x ∈ b.anchor then pairRep (v x) (w x) (hc _ hx x) else 1
  refine ⟨u,fun x hx ↦ ?_,?_⟩
  · rw [show u x = _ from dite_eq_left hx]
    exact ⟨onsite_pair (hv _ hx) (hw _) (hd _ hx _),
      fun rv rw ↦ Reference.tensor (hv _ hx) (hw _) (hd _ hx _) rv rw _⟩
  · apply product_sitewise (l := b.anchor.toList) (u := u) (v := v) (w := w)
    · intro i hi g
      rw [show u i = _ from dite_eq_left (Finset.mem_toList.mp hi)]
      rfl
    · exact fun i _ j hj g ↦ (hc _ (Finset.mem_toList.mp hj) _ g g).symm

theorem combine
    (hv : ∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x) ∧ Reference e (b.auxiliary x) (v x) ∧
      Onsite e (b.enlarged c x) (u x))
    (hw : ∀ x, Onsite e (extra b m t x) (w x) ∧ Reference e (extra b m t x) (w x)) :
    ∃ v' u' : Site → G →* U,
      (∀ x ∈ b.anchor, Onsite e (rawAux b m t x) (v' x) ∧ Reference e (rawAux b m t x) (v' x) ∧
        Onsite e (rawBlock b m t c x) (u' x)) ∧
      (∀ g, b.product v' g = b.product v g * b.product w g) ∧
      (∀ g, b.product u' g = b.product u g * b.product w g) := by
  have hd (i) (hi : i ∈ b.anchor) (j) : Disjoint (b.enlarged c i) (extra b m t j) := by
    rw [← b.block_net c hi]
    exact Finset.disjoint_sup_left.mpr fun _ _ ↦ extra_disjoint b m t c _ _
  obtain ⟨v',hv',hp⟩ := add_onsite (b := b) (R := b.auxiliary)
    (fun i h ↦ (hv i h).1) (fun i ↦ (hw i).1)
    (fun i h j ↦ (extra_disjoint b m t c i j).mono_left (b.aux_le_net c h))
  obtain ⟨u',hu',hq⟩ := add_onsite (b := b) (R := b.enlarged c)
    (fun i h ↦ (hv i h).2.2) (fun i ↦ (hw i).1) hd
  exact ⟨v',u',fun i h ↦ ⟨(hv' i h).1,(hv' i h).2 (hv i h).2.1 (hw i).2,(hu' i h).1⟩,hp,hq⟩

end Onsiteability.Pack
