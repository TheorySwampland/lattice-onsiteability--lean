import Onsiteability.AlignLayer

/-!
# A block between two selected cuts

The conditions concern the original segment light cones and placement of
auxiliaries. In particular no formula for the image of the enlarged block
is part of Between. That formula is derived for the same simultaneous layer.
-/

noncomputable section
namespace Onsiteability.Cut

variable {n : Site → Region} {arena : Set Site} {L r : ℕ}
  {u w : U} {S : Region} {ds : List BandLayout} {l : List Block}

def Between (n : Site → Region) (S : Region) (u : U) (ds : List BandLayout) (c : Block) : Prop :=
  ∃ a ∈ ds, ∃ b ∈ ds, ∃ K M H : Region,
    Segment u K M a.L a.R a.I a.O a.P b.R b.L b.I b.P b.O ∧
    K = a.W ⊔ b.V ⊔ M ∧
    c.sup n = K ⊔ (a.B ⊔ b.A ⊔ H) ∧ Disjoint S H ∧ Avoids ds (M ⊔ H)

theorem regroup {X Y Z A B H : Algebra} :
    X ⊔ Y ⊔ Z ⊔ (A ⊔ B ⊔ H) = X ⊔ A ⊔ (Y ⊔ B) ⊔ (Z ⊔ H) := by
  rw [sup_sup_sup_comm,sup_sup_sup_comm X Y]

theorem Between.normalizes {c : Block} (t : Between n S u ds c)
    (hu : LocalEven S u) (hs : ∀ d ∈ ds, d.Valid u S n arena L r)
    (ha : ∀ d ∈ ds, d.Aligned u w)
    (hf : ∀ M, Avoids ds M → ∀ X ∈ localAlg M, conjugate w X = X) :
    Normalizes (w*u) (c.sup n) := by
  obtain ⟨a,ma,b,mb,K,M,H,h,k,e,sh,hm⟩ := t
  have f : Disjoint S (a.B ⊔ b.A ⊔ H) := disjoint_sup_right.mpr
    ⟨disjoint_sup_right.mpr ⟨(hs a ma).fresh.mono_right le_sup_right,
      (hs b mb).fresh.mono_right le_sup_left⟩,sh⟩
  have z : image u (localAlg (a.B ⊔ b.A ⊔ H)) = localAlg (a.B ⊔ b.A ⊔ H) :=
    image_fixed (fun _ hx ↦ hu.fixes (Prod.disjoint_iff.mp f) hx)
  have inp : image u (localAlg (c.sup n)) =
      a.right u ⊔ b.left u ⊔ localAlg (M ⊔ H) := by
    rw [e,← local_sup K,image_sup,h.interval,z,← local_sup (a.B ⊔ b.A),
      ← local_sup a.B,← local_sup M,regroup]
    rfl
  rw [Normalizes,image_mul,inp,image_sup,image_sup,(ha a ma).2,(ha b mb).1,
    image_fixed (hf _ hm),local_sup,local_sup,e,k,sup_sup_sup_comm (a.W ⊔ b.V) M,
    sup_sup_sup_comm a.W b.V]

theorem align_all (hu : LocalEven S u) (hn : Separated n) (hd : Spaced ds)
    (hs : ∀ d ∈ ds, d.Valid u S n arena L r) (ht : ∀ c ∈ l, Between n S u ds c) :
    ∃ g : Layer, ValidLayer n arena L r g ∧ Blockwise n l (layerValue g * u) := by
  obtain ⟨g,hg,_,ha,hf⟩ := first_layer hu.1 hn hd hs
  exact ⟨g,hg,fun c hc ↦ (ht c hc).normalizes hu hs ha hf⟩

end Onsiteability.Cut
