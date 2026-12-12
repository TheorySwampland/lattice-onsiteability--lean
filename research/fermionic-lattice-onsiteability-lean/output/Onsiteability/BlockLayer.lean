import Onsiteability.ParitySweep

/-! # Blockwise even implementations in a single disjoint layer -/

noncomputable section
namespace Onsiteability.Cut

variable {n : Site → Region} {L r : ℕ} {a : Block} {l : List Block} {u v : U}

def FixesParity (n : Site → Region) (l : List Block) (u : U) : Prop :=
  ∀ c ∈ l, conjugate u (regionParity (c.sup n)).val = (regionParity (c.sup n)).val

def AgreesOn (u v : U) (R : Region) : Prop :=
  ∀ X ∈ localAlg R, conjugate u X = conjugate v X

theorem AgreesOn.sup {A B : Region} (a : AgreesOn u v A) (b : AgreesOn u v B) :
    AgreesOn u v (A ⊔ B) := by
  let E := StarAlgHom.equalizer (conjugate u).toStarAlgHom (conjugate v).toStarAlgHom
  have e : localAlg A ⊔ localAlg B ≤ E := sup_le (fun _ hx ↦ a _ hx) (fun _ hx ↦ b _ hx)
  rw [local_sup] at e
  exact fun _ hx ↦ e hx

theorem agree_all (h : ∀ c ∈ l, AgreesOn u v (c.sup n)) :
    AgreesOn u v ((sites l).sup n) := by
  induction l with
  | nil =>
    rw [sites,Finset.sup_empty]
    intro X hx
    have hbot : localAlg ⊥ ≤ (⊥ : Algebra) := StarAlgebra.adjoin_le (by simp [generator])
    obtain ⟨z,rfl⟩ := StarSubalgebra.mem_bot.mp (hbot hx)
    exact ((conjugate u).toAlgEquiv.commutes z).trans ((conjugate v).toAlgEquiv.commutes z).symm
  | cons a l ih =>
    rw [sites,Finset.sup_union]
    exact (h _ (List.mem_cons_self ..)).sup (ih fun _ hc ↦ h _ (List.mem_cons_of_mem _ hc))

theorem Path.block_layer (p : Path n L r l) (hn : Separated n) (h : Blockwise n l v)
    (k : FixesParity n l v) :
    ∃ g : Layer, ValidLayer n (sites l) L r g ∧
      ∀ c ∈ l, AgreesOn (layerValue g) v (c.sup n) := by
  induction l with
  | nil => exact ⟨[],by simp [ValidLayer],by simp⟩
  | cons a l ih =>
    obtain ⟨g,hg,hg'⟩ := ih p.tail (fun _ hc ↦ h _ (List.mem_cons_of_mem _ hc))
      (fun _ hc ↦ k _ (List.mem_cons_of_mem _ hc))
    have ha : a ∈ a::l := List.mem_cons_self
    obtain ⟨t,ht,ht'⟩ := (h a ha).inner_even (k a ha)
    have valid : Gate.Valid ⟨a,t⟩ n (sites (a::l)) L r :=
      ⟨p.nonempty ha,Finset.coe_subset.mpr (mem_sites ha),p.size a ha,ht⟩
    refine ⟨_,cons_valid hg (by rw [sites]; exact Finset.subset_union_right) valid p.split,
      fun c hc X hx ↦ ?_⟩
    change conjugate (t * layerValue g) X = _
    rw [conjugate_mul]
    rcases List.mem_cons.mp hc with e | e
    · subst c
      rw [hg.local_value.fixes (hn.on_sets p.split.symm) hx,ht' X hx]
    · rw [hg' c e X hx]
      exact ht.fixes (hn.on_sets (p.split.mono_right (mem_sites e))) ((h c hc).carries X hx)

theorem residual (h : Blockwise n l u) (k : Blockwise n l v)
    (m : Matches n l v u) : Blockwise n l (u⁻¹*v) ∧ FixesParity n l (u⁻¹*v) := by
  refine ⟨fun c hc ↦ (h c hc).inv.mul (k c hc),fun c hc ↦ ?_⟩
  rw [conjugate_mul,← m c hc,← conjugate_mul,inv_mul_cancel,conjugate_one]

theorem Path.finish (p : Path n L r l) (hn : Separated n)
    (h : Blockwise n l u) (k : Blockwise n l v) (m : Matches n l v u) :
    ∃ g : Layer, ValidLayer n (sites l) L r g ∧
      AgreesOn (u * layerValue g) v ((sites l).sup n) := by
  obtain ⟨a,b⟩ := residual h k m
  obtain ⟨g,hg,he⟩ := p.block_layer hn a b
  refine ⟨g,hg,fun X hx ↦ ?_⟩
  rw [conjugate_mul,agree_all he X hx,← conjugate_mul,mul_inv_cancel_left]

end Onsiteability.Cut
