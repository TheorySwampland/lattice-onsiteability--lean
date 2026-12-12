import Onsiteability.BlockPath

/-!
# Two layers matching arbitrary block parity flips away from one endpoint

Reversing the two layers and taking adjoints does not change the sign on
any block parity. This supplies a free first edge in the induction.
The first block may be a buffer at an open end.
-/

noncomputable section
namespace Onsiteability.Cut

variable {n : Site → Region} {L r : ℕ} {a b : Block} {l : List Block} {u v : U}

def Signs (n : Site → Region) (l : List Block) (v : U) : Prop :=
  ∀ b ∈ l, ParitySign v (b.sup n)

def Matches (n : Site → Region) (l : List Block) (v u : U) : Prop :=
  ∀ b ∈ l, conjugate u (regionParity (b.sup n)).val = conjugate v (regionParity (b.sup n)).val

def Blockwise (n : Site → Region) (l : List Block) (v : U) : Prop :=
  ∀ b ∈ l, Normalizes v (b.sup n)

theorem Blockwise.signs (h : Blockwise n l v) (g : Preserves v) : Signs n l v :=
  fun b hb ↦ (h b hb).sign g

theorem preserve_layers {s t : Layer} {S T : Block} (hs : ValidLayer n S L r s)
    (ht : ValidLayer n T L r t) : Preserves (layerValue s * layerValue t) :=
  (preserves_even hs.local_value.2).mul (preserves_even ht.local_value.2)

theorem Path.step (p : Path n L r (a::b::l)) (hn : Separated n)
    (hu : LocalEven ((sites (b::l)).sup n) u) (hw : Blockwise n (b::l) u)
    (hv : Preserves u) (hm : Matches n l v u) (hb : ParitySign v (b.sup n)) :
    ∃ t : U, LocalEven (a.sup n ⊔ b.sup n) t ∧
      Blockwise n (a::b::l) (t * u⁻¹) ∧ Matches n (b::l) v (t * u⁻¹) := by
  have ns := hw.signs hv
  obtain ⟨t,ht,ta,tb,te⟩ := bond_choice (Prod.disjoint_iff.mpr (hn.on_sets p.neighbor)) p.head p.tail.head
    ((hw b (List.mem_cons_self ..)).inv.sign hv.inv) hb
  have away {c : Block} (hc : c ∈ l) : Disjoint (a.sup n ⊔ b.sup n) (c.sup n) := by
    rw [← Finset.sup_union]
    exact Prod.disjoint_iff.mpr (hn.on_sets (p.away.mono_right (mem_sites hc)))
  refine ⟨t,ht,fun c hc ↦ ?_,fun c hc ↦ ?_⟩
  · rcases List.mem_cons.mp hc with rfl|hc
    · exact ta.mul (Normalizes.disjoint hu.inv (Prod.disjoint_iff.mpr (hn.on_sets p.split.symm)))
    have h := (hw c hc).inv
    rcases List.mem_cons.mp hc with rfl|hc
    · exact tb.mul h
    · exact (Normalizes.disjoint ht (away hc)).mul h
  · rcases List.mem_cons.mp hc with rfl|hc
    · exact te
    have e := ns c (List.mem_cons_of_mem _ hc)
    have fx := ht.fixes (Prod.disjoint_iff.mp (away hc))
      ((hw c (List.mem_cons_of_mem _ hc)).carries _ (regionParity_local _).1)
    rw [conjugate_mul,e.reverse,fx,hm c hc]

theorem Path.sweep (p : Path n L r (a::l)) (hn : Separated n) (hv : Signs n l v) :
    ∃ s t : Layer, ValidLayer n (sites (a::l)) L r s ∧ ValidLayer n (sites l) L r t ∧
      Blockwise n (a::l) (layerValue s * layerValue t) ∧
      Matches n l v (layerValue s * layerValue t) := by
  induction l generalizing a with
  | nil =>
    refine ⟨[],[],by simp [ValidLayer],by simp [ValidLayer],fun c _ ↦ ?_,by simp [Matches]⟩
    rw [show layerValue [] = 1 from rfl,one_mul]
    exact Normalizes.one _
  | cons b l ih =>
    obtain ⟨s,t,hs,ht,hw,hm⟩ := ih p.tail (fun c hc ↦ hv c (List.mem_cons_of_mem _ hc))
    have ht' : ValidLayer n (sites (b::l)) L r t :=
      ht.enlarge (Finset.coe_subset.mpr (by rw [sites]; exact Finset.subset_union_right))
    have he := hs.local_value.mul ht'.local_value
    obtain ⟨z,hz,hb,hf⟩ := p.step hn he hw (preserve_layers hs ht) hm (hv b (List.mem_cons_self ..))
    refine ⟨_,_,p.bond_layer hz ht.adj,hs.adj,?_⟩
    change Blockwise _ _ (z * layerValue (adjLayer t) * layerValue (adjLayer s)) ∧
      Matches _ _ _ (z * layerValue (adjLayer t) * layerValue (adjLayer s))
    rw [adjLayer_value,adjLayer_value,mul_assoc,← mul_inv_rev]
    exact ⟨hb,hf⟩

end Onsiteability.Cut
