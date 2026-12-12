import Onsiteability.DegreeExtension

/-!
# Endpoint degree of a pair of new Majoranas

The two-cochain can be arbitrary. Its closedness will only be needed
when comparing four-phases of two already even sets of associators.
-/

noncomputable section
namespace Onsiteability.OddEndpoint
open RegularNet

theorem cord_pair {R S : Region} {x y : Address} (hx : x ∈ R.1) (hy : y ∈ S.1) (b : Bit) :
    ∃ u v : U, EndpointPair R S u v ∧ parityPower (pairGate x y) b = u*v := by
  rcases bit_cases b with rfl|rfl
  · exact ⟨1,1,endpoint_one _ _,by simp⟩
  · exact ⟨majorana x,majorana y,⟨majorana_mem hx,majorana_mem hy,
      Or.inr ⟨majorana_odd _,majorana_odd _⟩⟩,parityPower_odd _⟩

theorem cord_degree {R S : Region} {x y : Address} (sep : Disjoint R S)
    (hx : x ∈ R.1) (hy : y ∈ S.1) (b : Bit) :
    EndDegree R (parityPower (pairGate x y) b) b := by
  rcases bit_cases b with rfl|rfl
  · rw [parityPower_one]
    exact EndDegree.even (LocalEven.one _)
  · rw [parityPower_odd,pairGate,EndDegree.left_iff sep (majorana_mem hy)]
    exact EndDegree.odd_factor (majorana_mem hx) (majorana_odd _)

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {F : Family G} {D : Disk} {r : ℕ} {I : Arc} {a : Restriction B} {i : IntervalChoice B}
  {A : Finset Site} {V : G →* U} {p : Collar a.cut D r F.cell}

/-- Attach any binary cochain to the actual interval. The quotient
is precisely the bilinear on the two new endpoint modes. -/
theorem insert_cochain (hb : a.BoundaryValid D r F s) (hf : i.Factors a D r I F.cell)
    (hs : A ⊆ a.cut.belt D r) (hp : p.add = partialNet B A) (room : Room i r)
    (P : SlotPath a.cut D r I A i.split) (χ : B → B → Bit) (V : G →* U) :
    let b := a.enlarged s p V
    ∃ j : IntervalChoice B, j.Factors b D r I F.cell ∧ j.split = i.split ∧
      j.interval b D r I = fun g h ↦
        cord χ (mode 1 P.i) (mode 1 P.k) g h * i.interval b D r I g h := by
  obtain ⟨l,q,hj,_,_⟩ := attached_factors s V χ p P hb hf hs hp room i.cochain
  have m (u : Site) (hu : u ∈ A) : mode 1 u ∈ (a.cut.inside.sup p.add).1 :=
    (SlotPath.all_le hp hs hu).1 (by simp [slot])
  have x := m _ P.start.1
  have y := m _ P.finish.1
  refine ⟨attach s V χ i (mode 1 P.i) (mode 1 P.k) l q i.cochain,hj,rfl,?_⟩
  funext g h
  rw [attached_interval s V χ l q i.cochain p hb hf x y]
  exact ((hf.interval_range g h).localEven.commute
    (power_local (pair_local x y) (χ g h)) (Prod.disjoint_iff.mp p.disjoint)).eq

end Onsiteability.OddEndpoint
