import Onsiteability.Between

/-!
# Depth-four even normal form on a finite strip or ring

All assumptions refer to the input action, the two-sided window and
segment geometry, and the physical placement of the enlarged registers.
Depth is four independently of the number of cuts. The given diameter
bound need only dominate the specified regions and 4.
-/

noncomputable section
namespace Onsiteability.Cut

variable {n : Site → Region} {L r : ℕ} {u : U} {S : Region}
  {ds : List BandLayout} {a arena : Block} {l : List Block}

theorem four_valid {g x y z : Layer} {D : Block} (h : ValidLayer n arena L r g)
    (t : Triple n D L r x y z) (hd : D ⊆ arena) (hr : 4 ≤ r) :
    ValidCircuit n arena L r [adjLayer g,x,y,z] := by
  refine ⟨hr,fun k hk ↦ ?_⟩
  rcases List.mem_cons.mp hk with rfl|hk
  · exact h.adj
  · exact ((t.valid (by omega)).2 _ hk).enlarge (Finset.coe_subset.mpr hd)

theorem four_value (g x y z : Layer) :
    value [adjLayer g,x,y,z] = (layerValue g)⁻¹ * value [x,y,z] :=
  congrArg (· * value [x,y,z]) (adjLayer_value g)

/-- Only the first block of the path is a parity buffer. The arena can
also contain the additional outer margins needed for the alignment gates. -/
theorem four_open (hn : Separated n) (hu : LocalEven S u) (hr : 4 ≤ r)
    (p : Path n L r (a::l)) (sub : sites (a::l) ⊆ arena)
    (hd : Spaced ds) (hs : ∀ d ∈ ds, d.Valid u S n arena L r)
    (ht : ∀ c ∈ l, Between n S u ds c) :
    ∃ C : Circuit, C.length = 4 ∧ ValidCircuit n arena L r C ∧
      AgreesOn (value C) u ((sites l).sup n) := by
  obtain ⟨g,hg,b⟩ := align_all hu hn hd hs ht
  have hv := (preserves_even hg.local_value.2).mul (preserves_even hu.2)
  obtain ⟨x,y,z,t,eq⟩ := p.open_strip hn hv b
  refine ⟨[adjLayer g,x,y,z],rfl,four_valid hg t sub hr,fun X hx ↦ ?_⟩
  rw [four_value,conjugate_mul,eq X hx,← conjugate_mul,inv_mul_cancel_left]

/-- Exact original unitary on the ring, including the scalar. The initial
unitary has no action on the added factors. -/
theorem four_ring (hn : Separated n) (hu : LocalEven S u) (hr : 4 ≤ r)
    (p : Path n L r (a::l)) (sub : S ≤ (sites (a::l)).sup n)
    (hd : Spaced ds) (hs : ∀ d ∈ ds, d.Valid u S n (sites (a::l)) L r)
    (ht : ∀ c ∈ a::l, Between n S u ds c) :
    ∃ C : Circuit, C.length = 4 ∧ ValidCircuit n (sites (a::l)) L r C ∧ value C = u := by
  obtain ⟨g,hg,b⟩ := align_all hu hn hd hs ht
  obtain ⟨x,y,z,t,eq⟩ := p.ring hn (hg.local_value.mul (hu.mono sub)) b
  refine ⟨[adjLayer g,x,y,z],rfl,four_valid hg t (Finset.Subset.refl _) hr,?_⟩
  rw [four_value,eq,inv_mul_cancel_left]

end Onsiteability.Cut
