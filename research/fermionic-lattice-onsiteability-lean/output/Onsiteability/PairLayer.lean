import Onsiteability.Route
import Onsiteability.Crossing

/-!
# An exact depth-two circuit for a distant Majorana bilinear

At a step of the recursion we adjoint both layers of the tail, in reverse
order. This leaves the new neighbor free in the first layer. The correction
of the new gate is computed as an operator, including the sign. Its support
is only the first edge.
-/

noncomputable section
namespace Onsiteability

theorem pair_contract {R : Region} {x m : Address} (hx : x ∈ R.1) (hm : m ∈ R.1)
    (y : Address) : LocalEven R (pairGate x y * pairGate m y) := by
  by_cases h : m = y
  · subst y
    rw [show pairGate m m = 1 from majorana_self _,mul_one]
    exact pair_local hx hm
  have he : pairGate x y * pairGate m y = phase (-1) * pairGate x m := by
    rw [pairGate,pairGate,pairGate,mul_assoc,← mul_assoc (majorana y),
      majorana_anticomm (Ne.symm h),neg_mul,mul_assoc (majorana m),majorana_self,mul_one,
      mul_neg,phase_negative,neg_mul,one_mul]
  rw [he]
  exact (phase_local _ _).mul (pair_local hx hm)

variable {L r : ℕ} {n : Site → Region} {S T : Set Site} {i j k : Site} {l : Layer}

theorem ValidLayer.enlarge (hl : ValidLayer n S L r l) (h : S ⊆ T) :
    ValidLayer n T L r l := by
  refine ⟨hl.1,fun g hg ↦ ?_⟩
  obtain ⟨hp,ha,hr,hu⟩ := hl.2 g hg
  exact ⟨hp,ha.trans h,hr,hu⟩

theorem ValidLayer.prepend_edge (hl : ValidLayer n ((S \ {i}) \ {j}) L r l)
    {u : U} (hi : i ∈ S) (hj : j ∈ S) (hd : Small L r {i,j})
    (hu : LocalEven (({i,j} : Finset Site).sup n) u) :
    ValidLayer n S L r (⟨{i,j},u⟩ :: l) := by
  have hg : Gate.Valid ⟨{i,j},u⟩ n S L r := by
    refine ⟨Finset.insert_nonempty ..,?_,hd,hu⟩
    intro a ha
    rcases Finset.mem_insert.mp ha with h | h
    · exact h.symm ▸ hi
    · exact (Finset.mem_singleton.mp h).symm ▸ hj
  constructor
  · refine List.pairwise_cons.mpr ⟨fun g h ↦ Finset.disjoint_left.mpr ?_,hl.1⟩
    intro a ha hb
    have hh := (hl.2 g h).2.1 hb
    rcases Finset.mem_insert.mp ha with e | e
    · exact hh.1.2 e
    · exact hh.2 (Finset.mem_singleton.mp e)
  · intro g h
    rcases List.mem_cons.mp h with e | e
    · exact e.symm ▸ hg
    · exact (hl.enlarge (T := S) (fun _ p ↦ p.1.1)).2 g e

variable (f : Site → Address)

/-- The second layer avoids the first vertex. -/
theorem Route.pair_layers (t : Route L r S i k) (hf : ∀ a ∈ S, f a ∈ (n a).1) :
    ∃ l d : Layer, ValidLayer n S L r l ∧ ValidLayer n (S \ {i}) L r d ∧
      layerValue l * layerValue d = pairGate (f i) (f k) := by
  induction t with
  | @stop S i hi =>
    exact ⟨[],[],by simp [ValidLayer],by simp [ValidLayer],by simp [layerValue,pairGate]⟩
  | @step S i j k hi hd t ih =>
    obtain ⟨l,d,hl,hd',he⟩ := ih (fun a ha ↦ hf a ha.1)
    have hj := t.start.1
    let u := pairGate (f i) (f k) * pairGate (f j) (f k)
    have hm (a : Site) (ha : a ∈ S) (he : a ∈ ({i,j} : Finset Site)) :
        f a ∈ (({i,j} : Finset Site).sup n).1 :=
      (show (n a).1 ⊆ (({i,j} : Finset Site).sup n).1 from (show n a ≤ _ from Finset.le_sup (f := n) he).1) (hf a ha)
    have hu : LocalEven (({i,j} : Finset Site).sup n) u :=
      pair_contract (hm i hi (by simp)) (hm j hj (by simp)) _
    refine ⟨_,_,hd'.adj.prepend_edge hi hj hd hu,hl.adj,?_⟩
    change u * layerValue (adjLayer d) * layerValue (adjLayer l) = _
    rw [adjLayer_value,adjLayer_value,mul_assoc,← mul_inv_rev,he]
    exact mul_inv_cancel_right _ _

theorem Route.pair_implemented (t : Route L r S i k)
    (hf : ∀ a ∈ S, f a ∈ (n a).1) (hr : 2 ≤ r) (b : Bit) :
    Implemented n S L r (parityPower (pairGate (f i) (f k)) b) := by
  rcases bit_cases b with rfl | rfl
  · exact ⟨[],by simp [ValidCircuit],by simp [value]⟩
  obtain ⟨l,d,hl,hd,he⟩ := t.pair_layers f hf
  have hd' := hd.enlarge (T := S) Set.sdiff_subset
  refine ⟨[l,d],⟨hr,?_⟩,?_⟩
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact hl
    · exact hd'
  · simp [value,he]

end Onsiteability
