import Onsiteability.Necessity
import Onsiteability.Character
import Onsiteability.Support

/-!
# From full inner actions to exact finite-volume conjugation

This is the scalar correction of the original manuscript with the actual local net
and the actual permitted onsite stabilization. One phase-adjusted target block
suffices. None of the chosen circuits, dimensions or uniform bounds are changed.
-/

noncomputable section
namespace Onsiteability

theorem scalar_unitary_of_empty {u : U} (hu : LocalEven ⊥ u) :
    ∃ z : Phase, u = phase z := by
  have hbot : localAlg ⊥ ≤ (⊥ : StarSubalgebra ℂ Op) :=
    StarAlgebra.adjoin_le (by simp [generator])
  obtain ⟨z, hz⟩ := StarSubalgebra.mem_bot.mp (hbot hu.1)
  let _ := hilbert_nontrivial
  have hl : star z * z = 1 := by
    apply (algebraMap ℂ Op).injective
    rw [map_mul, algebraMap_star_comm, hz, u.property.1, map_one]
  have hr : z * star z = 1 := by rw [mul_comm, hl]
  exact ⟨⟨z, hl, hr⟩, Subtype.ext hz.symm⟩

/-- Equality on the complete finite graded algebra has exactly scalar ambiguity.
The proof does not assume equality of conjugation on the spectator Hilbert space. -/
theorem scalar_of_equal_ad {R : Region} {u v : U}
    (hu : LocalEven R u) (hv : LocalEven R v)
    (h : ∀ X ∈ localAlg R, conjugate u X = conjugate v X) :
    ∃ z : Phase, u = phase z * v := by
  have hfix (X) (hx : X ∈ localAlg R) : conjugate (v⁻¹*u) X = X := by
    rw [conjugate_mul, h _ hx, ← conjugate_mul, inv_mul_cancel, conjugate_one]
  have he := supported_remove (R := ⊥) (T := R) (by simpa using hv.inv.mul hu) hfix
  obtain ⟨z,hz⟩ := scalar_unitary_of_empty he.localEven
  exact ⟨z, by rw [(phase_central z v).eq, ← hz, mul_inv_cancel_left]⟩

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {F : Family G}
  {L r : ℕ}

namespace Blocking

variable (b : Blocking L) (c : Cell)

theorem nonempty_anchor (hl : 0 < L) : b.anchor.Nonempty := by
  have hm : ((0,0) : Site) ∈ torus L := by
    apply Finset.mem_product.mpr
    constructor <;> rw [mem_segment] <;> dsimp <;> omega
  rw [← b.covers] at hm
  obtain ⟨x, hx, _⟩ := Finset.mem_biUnion.mp hm
  exact ⟨x,hx⟩

theorem all_registers :
    (torus L).sup (b.net c) = (torus L).sup c.net ⊔ b.anchor.sup b.auxiliary := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx ↦ ?_
    refine sup_le (le_sup_of_le_left (Finset.le_sup hx)) ?_
    split
    · exact le_sup_of_le_right (Finset.le_sup ‹x ∈ b.anchor›)
    · exact bot_le
  · refine sup_le (Finset.sup_mono_fun fun x _ ↦ b.le_net c x) ?_
    refine Finset.sup_le fun x hx ↦ ?_
    exact Finset.le_sup_of_le (b.block_subset_torus hx (b.rooted x hx)) (b.aux_le_net c hx)

theorem target_rep {u : Site → G →* U}
    (hu : ∀ x ∈ b.anchor, Onsite e (b.enlarged c x) (u x)) :
    ∃ V : G →* U, Onsite e ((torus L).sup (b.net c)) V ∧ ∀ g, V g = b.product u g := by
  rw [← b.covers, Finset.sup_biUnion]
  refine assemble_finset (S := b.anchor) (R := fun x ↦ (b.block x).sup (b.net c)) (u := u) ?_ ?_
  · exact fun i hi j hj hne ↦ Prod.disjoint_iff.mpr
      ((b.net_geometric c).separated.on_sets (b.separate _ hi _ hj hne))
  · intro i hi
    rw [b.block_net c hi]
    exact hu i hi

theorem source_rep {v : Site → G →* U} (hv : ∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x))
    {u : G →* U} (hu : Onsite e ((torus L).sup c.net) u)
    {W : Circuit} (hw : ValidCircuit (b.net c) (torus L) L r W) :
    ∃ A : G →* U, Onsite e ((torus L).sup (b.net c)) A ∧
      ∀ g, A g = value W * (u g * b.product v g) * (value W)⁻¹ := by
  obtain ⟨Z,hz,hproduct⟩ := assemble_finset (S := b.anchor) (R := b.auxiliary) (u := v)
    (fun x _ y _ hxy ↦ b.auxiliary_separated x y hxy) hv
  have hd := b.physical_disjoint c (torus L) b.anchor
  let P := pairRep u Z (fun g k ↦ (hu.1 g).commute (hz.1 k) (Prod.disjoint_iff.mp hd))
  have hp : Onsite e ((torus L).sup (b.net c)) P := by
    rw [b.all_registers]
    exact onsite_pair hu hz hd
  refine ⟨(MulAut.conj (value W)).toMonoidHom.comp P, ⟨?_, ?_⟩, ?_⟩
  · intro g
    exact (hw.local_value.mul (hp.1 g)).mul hw.local_value.inv
  · change value W * P (parity e) * (value W)⁻¹ = _
    rw [hp.2, hw.local_value.commutes_parity.symm.eq, mul_inv_cancel_right]
  · intro g
    change value W * (u g * Z g) * (value W)⁻¹ = _
    rw [hproduct]
    rfl

end Blocking

/-- The precise automorphism test corresponding to one compatible torus.
The equality is on all operators, and no phase or character is included. -/
def OnsiteAdAt (e : Extension G B) (F : Family G) (r L : ℕ) : Prop :=
  ∃ (b : Blocking L) (v u : Site → G →* U) (W : Circuit),
    b.Bounded r ∧
    (∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x) ∧
      Reference e (b.auxiliary x) (v x) ∧ Onsite e (b.enlarged F.cell x) (u x)) ∧
    ValidCircuit (b.net F.cell) (torus L : Set Site) L r W ∧
    ∀ g X, X ∈ localAlg ((torus L).sup (b.net F.cell)) →
      conjugate (value W * (F.op L g * b.product v g) * (value W)⁻¹) X =
        conjugate (b.product u g) X

theorem OnsiteAt.to_ad (h : OnsiteAt e F r L) : OnsiteAdAt e F r L := by
  obtain ⟨b,v,u,W,hb,hv,hw,he⟩ := h
  exact ⟨b,v,u,W,hb,hv,hw, fun g _ _ ↦ by rw [he g]⟩

theorem OnsiteAdAt.to_exact (h : OnsiteAdAt e F r L) (hl : 0 < L)
    (U₀ : G →* U) (hu₀ : Onsite e ((torus L).sup F.cell.net) U₀)
    (hu : ∀ g, U₀ g = F.op L g) : OnsiteAt e F r L := by
  obtain ⟨b,v,u,W,hb,hv,hw,he⟩ := h
  obtain ⟨x,hx⟩ := b.nonempty_anchor hl
  obtain ⟨A,ha,haeq⟩ := b.source_rep F.cell (fun i hi ↦ (hv i hi).1) hu₀ hw
  obtain ⟨V,ht,hteq⟩ := b.target_rep F.cell (fun i hi ↦ (hv i hi).2.2)
  have hs (g) : ∃ z, A g = phase z * V g := by
    refine scalar_of_equal_ad (ha.1 g) (ht.1 g) (fun X hX ↦ ?_)
    rw [haeq, hu, hteq]
    exact he _ _ hX
  obtain ⟨u',ht',hval⟩ := correct_target b F.cell x hx (fun i hi ↦ (hv i hi).2.2)
    A V hteq (ha.2.trans ht.2.symm) hs
  refine ⟨b,v,u',W,hb,fun i hi ↦ ⟨(hv i hi).1,(hv i hi).2.1,ht' i hi⟩,hw,fun g ↦ ?_⟩
  rw [← hval, haeq, hu]

/-- The automorphism version of the conclusion, defined solely to prove
the exact scalar correction. The original statement still uses exact unitaries. -/
def StablyAd (e : Extension G B) (F : Family G) : Prop :=
  ∃ q' N r : ℕ, 0 < q' ∧ F.cell.q ∣ q' ∧ ∀ L, Compatible q' N L → OnsiteAdAt e F r L

theorem scalar_lift (h : Admissible e F) : StablyAd e F ↔ StablyOnsite e F := by
  constructor
  · rintro ⟨q,N,r,hq,hd,hs⟩
    obtain ⟨n,a,hv⟩ := h
    refine ⟨q,max N n,r,hq,hd,fun L hL ↦ ?_⟩
    obtain ⟨hn,hn'⟩ := max_le_iff.mp hL.2.1
    obtain ⟨hc,hm,h1,hp⟩ := hv L ⟨hL.1,hn',dvd_trans hd hL.2.2⟩
    let U₀ : G →* U := ⟨⟨F.op L,h1⟩, fun g k ↦ (hm g k).symm⟩
    exact (hs L ⟨hL.1,hn,hL.2.2⟩).to_exact hL.1 U₀
      ⟨fun g ↦ (hc g).2.local_value,hp⟩ (fun _ ↦ rfl)
  · rintro ⟨q,N,r,hq,hd,hs⟩
    exact ⟨q,N,r,hq,hd,fun L hL ↦ (hs L hL).to_ad⟩

end Onsiteability
