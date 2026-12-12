import Onsiteability.CompatiblePadding
import Onsiteability.RegularNet

/-!
# Fresh graded regular devices at any set of unused collar sites

At the test level there is one optional device per site. This construction
therefore checks availability explicitly. It uses no interior auxiliaries
and it retains the same cutoff. The exact dimension bound is twice the
order of the quotient.
-/

noncomputable section
namespace Onsiteability.RegularNet

def device (B : Type) : Device := ⟨1,Nat.card B - 1⟩

theorem device_dim (B : Type) [Group B] [Finite B] :
    (device B).dim = 2 * Nat.card B := by
  have hn : 0 < Nat.card B := Nat.card_pos
  simp [device,Device.dim, Nat.sub_add_cancel hn]

def partialNet (B : Type) (A : Finset Site) (i : Site) : Region :=
  if i ∈ A then slot B 1 i else ⊥

theorem partial_geometric (B : Type) (A : Finset Site) : Geometric (partialNet B A) := by
  intro i
  by_cases hi : i ∈ A
  · rw [partialNet,ite_eq_left hi]
    exact geometric B 1 i
  · simp [partialNet,hi,Located]

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {d : Cut} {D : Disk} {r : ℕ} {A : Finset Site}

theorem disjoint (B : Type) (c : Cell) (ha : ∀ i ∈ A, d.pad i = none) :
    Disjoint (d.inside.sup (d.net D r c)) (d.inside.sup (partialNet B A)) := by
  refine Finset.disjoint_sup_left.mpr fun i _ ↦ Finset.disjoint_sup_right.mpr fun j _ ↦ ?_
  by_cases hj : j ∈ A
  · rw [partialNet,ite_eq_left hj,asDevice,Cut.net,disjoint_sup_left]
    refine ⟨Device.disjoint _ _ (Or.inr (by decide)),?_⟩
    split
    · by_cases h : i = j
      · subst i
        rw [ha _ hj]
        exact disjoint_bot_left
      · cases d.pad i with
        | none => exact disjoint_bot_left
        | some u => exact Device.disjoint u _ (Or.inl h)
    · exact disjoint_bot_left
  · rw [partialNet,ite_eq_right hj]
    exact disjoint_bot_right

def collar (B : Type) [Group B] [Finite B] (c : Cell)
    (hd : d.Valid D r) (hs : A ⊆ d.belt D r)
    (ha : ∀ i ∈ A, d.pad i = none) (hr : 2 * Nat.card B ≤ r) : Collar d D r c where
  pad i := if i ∈ A then some (device B) else d.pad i
  add := partialNet B A
  valid := by
    refine ⟨hd.1,hd.2.1,fun i hi a h ↦ ?_⟩
    change (if i ∈ A then some (device B) else d.pad i) = some a at h
    split at h
    · cases h
      rwa [device_dim]
    · exact hd.2.2 i hi a h
  net_eq := by
    funext i
    by_cases hi : i ∈ A
    · obtain ⟨hi₁,hi₂⟩ := Finset.mem_inter.mp (hs hi)
      simp [Cut.net,hi,hi₁,hi₂,ha _ hi,partialNet,asDevice,device,Cut.belt]
    · simp [Cut.net,partialNet,hi,Cut.belt]
  geometric := partial_geometric B A
  disjoint := disjoint B c ha

theorem product_action (s : Section e) (he : Central e) (c : Cell)
    (hd : d.Valid D r) (hs : A ⊆ d.belt D r)
    (ha : ∀ i ∈ A, d.pad i = none) (hr : 2 * Nat.card B ≤ r) :
    ∃ p : Collar d D r c, ∃ (w : Site → G →* U) (V : G →* U),
      (∀ i, Onsite e (p.add i) (w i) ∧ Reference e (p.add i) (w i)) ∧
      (∀ g, V g = onsiteProduct d.inside.toList w g) ∧
      p.add = partialNet B A ∧ Onsite e (d.inside.sup p.add) V ∧
      (∀ g, DiskQCA p.add d.inside r (V g)) ∧
      ∀ i ∈ A, SpinTwist V (mode 1 i) (label B 1 i) := by
  choose v hv href ht using single s he 1
  let w (i : Site) : G →* U := if i ∈ A then v i else 1
  have hw (i : Site) : Onsite e (partialNet B A i) (w i) := by
    by_cases hi : i ∈ A
    · simpa only [partialNet,w,ite_eq_left hi] using hv i
    · rw [partialNet,ite_eq_right hi,show w i = 1 from ite_eq_right hi]
      exact ⟨fun _ ↦ LocalEven.one _,(parity_bosonic (by rfl)).symm⟩
  have ref (i : Site) : Reference e (partialNet B A i) (w i) := by
    by_cases hi : i ∈ A
    · simpa only [partialNet,w,ite_eq_left hi] using href i
    · simp only [partialNet,w,ite_eq_right hi]
      obtain ⟨⟨hm,hn,ha,hi,hs⟩,hp⟩ := empty_even_ray
      exact ⟨1,hm,hn,ha,hi,hs,hp,one_mul _,fun _ ↦ one_mul _⟩
  obtain ⟨V,hV,hp,hq⟩ := onsite_product_disk (A := d.inside) (partial_geometric B A)
    (fun i _ ↦ hw i) r
  refine ⟨collar B c hd hs ha hr,w,V,fun i ↦ ⟨hw i,ref i⟩,hp,rfl,hV,hq,fun i hi g ↦ ?_⟩
  have hn : i ∈ d.inside := (Finset.mem_inter.mp (hs hi)).1
  have hm : mode 1 i ∈ (partialNet B A i).1 := by simp [partialNet,hi,slot]
  have heq : act (V g) (majorana (mode 1 i)) = act (v i g) (majorana (mode 1 i)) := by
    rw [hp,← show w i = v i from ite_eq_left hi]
    exact Subtype.ext (onsiteProduct_exact (partial_geometric B A).separated (fun j _ ↦ hw j)
      (Finset.nodup_toList _) (Finset.mem_toList.mpr hn) g (majorana_mem hm))
  rw [majoranaTwist,heq]
  exact ht i g

theorem action (s : Section e) (he : Central e) (c : Cell)
    (hd : d.Valid D r) (hs : A ⊆ d.belt D r)
    (ha : ∀ i ∈ A, d.pad i = none) (hr : 2 * Nat.card B ≤ r) :
    ∃ p : Collar d D r c, ∃ V : G →* U,
      p.add = partialNet B A ∧ Onsite e (d.inside.sup p.add) V ∧
      (∀ g, DiskQCA p.add d.inside r (V g)) ∧
      ∀ i ∈ A, SpinTwist V (mode 1 i) (label B 1 i) := by
  obtain ⟨p,_,V,_,_,t⟩ := product_action s he c hd hs ha hr
  exact ⟨p,V,t⟩

end Onsiteability.RegularNet
