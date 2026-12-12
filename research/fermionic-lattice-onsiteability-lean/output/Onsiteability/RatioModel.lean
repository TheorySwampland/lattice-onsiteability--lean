import Onsiteability.ReadRatio
import Onsiteability.ImageChange

/-!
# Scalar descent from a common local action on resetting matrix units

The diagonal phase H at each volume may be an arbitrary function of the
entire field. Only the adjoint ratios are specified by one fixed local rule.
-/

noncomputable section
namespace Onsiteability
open Density Interaction Texture

variable {G B L : Type} [Group G] [Group B] [MulAction B L]
  {e : Extension G B} {F : Family G} {o : L} {f : B → Density.Rule L Angle}

def RatioAt (e : Extension G B) (F : Family G) (o : L) (f : B → Density.Rule L Angle)
    (q m r : ℕ) : Prop :=
  ∃ (b : Blocking (q*m)) (v u : Site → G →* U),
    b.Bounded r ∧
    (∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (v x) ∧
      Reference e (b.auxiliary x) (v x) ∧ Onsite e (b.enlarged F.cell x) (u x)) ∧
    ∃ (n : ℕ) (p : Readout L (Fin n) (b.net F.cell) (q*m) q m r),
      ∀ g, ∃ H : (Square m → L) → Angle,
        Observed p ((b.product u g)⁻¹ * (F.op (q*m) g * b.product v g)) o (f (e.rightHom g)) ∧
        ∀ i, ∃ j,
          p.label j = e.rightHom g • p.label i ∧
          p.P j * ((b.product u g).val * p.P i) = (b.product u g).val * p.P i ∧
          (F.op (q*m) g * b.product v g).val * p.P i =
            scalar (H (fun w ↦ p.label i (rep w))) * ((b.product u g).val * p.P i)

def RatioModel (e : Extension G B) (F : Family G) (o : L) (f : B → Density.Rule L Angle) : Prop :=
  ∃ q M r : ℕ, 0 < q ∧ F.cell.q ∣ q ∧ ∀ m, M ≤ m → RatioAt e F o f q m r

theorem RatioAt.fullScalar {q m r k : ℕ} (h : RatioAt e F o f q m r)
    (hk : ∀ g, Depends k (f g)) (hm : 4*k < m) :
    FullScalarAt e F (fun g ↦ density o (f g)) (q*m) q m r := by
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨b,v,u,hb,hv,n,p,hp⟩ := h
  obtain ⟨_,ho,_⟩ := hp 1
  refine ⟨b,v,u,hb,hv,n,p,ho.full,fun g ↦ ?_⟩
  obtain ⟨H,hr,he⟩ := hp g
  have hd (i : Fin n) : Eigen ((b.product u g)⁻¹ * (F.op (q*m) g * b.product v g))
      (p.P i) (H (fun w ↦ p.label i (rep w))) := by
    obtain ⟨_,_,_,ha⟩ := he i
    exact relative_eigen ha
  refine ⟨H (fun _ ↦ o),fun i ↦ ?_⟩
  obtain ⟨j,hj,ht,ha⟩ := he i
  rw [hr.total (H := H) (hk _) hm hd i] at ha
  exact ⟨j,hj,ht,ha⟩

variable [Finite B]

theorem RatioModel.fullScalar (h : RatioModel e F o f) :
    FullScalar e F (fun g ↦ density o (f g)) := by
  classical
  let _ := Fintype.ofFinite B
  choose k hk using fun g ↦ bounded_support (f g)
  let K := Finset.univ.sup k
  have hK (g : B) : Depends K (f g) :=
    fun x y he ↦ hk g x y (fun _ hi ↦ he _ (box_mono
      (Finset.le_sup (f := k) (Finset.mem_univ g)) hi))
  obtain ⟨q,M,r,hq,hqd,hr⟩ := h
  exact ⟨q,M+4*K+1,r,hq,hqd,fun m hm ↦
    (hr m (by omega)).fullScalar hK (by omega)⟩

theorem ratio_image_onsite (s : Section e) (he : Central e) (hF : Admissible e F)
    (h : RatioModel e F o f)
    (hm : ∀ z a₁ a₂ c, Lifts (recenter (fun g ↦ density o (f g)) z) a₁ a₂ c →
      InImage s (strong o c)) : StablyOnsite e F :=
  full_image_sufficient s he hF h.fullScalar o hm

theorem cyclic_ratio_onsite [IsCyclic B] (he : Central e) (hF : Admissible e F)
    (h : RatioModel e F o f) : StablyOnsite e F :=
  cyclic_full_onsite he hF h.fullScalar o

end Onsiteability
