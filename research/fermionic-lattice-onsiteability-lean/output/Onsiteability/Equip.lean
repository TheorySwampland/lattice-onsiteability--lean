import Onsiteability.Combine
import Onsiteability.JointColumn
import Onsiteability.PackWitness

/-!
# Supplying the missing target modes in a fixed scalar action

No coordinate of the old alphabet is assumed free. Adjoin the same
honest factor with a phase-one invariant ray on the two sides, refine
the readout, and pack the extra label back into each single device.
-/

noncomputable section
namespace Onsiteability.Pack
open Texture Density

variable {G B L : Type} [Group G] [Group B] [Fintype B] [MulAction B L]
  {e : Extension G B} (s : Section e) {F : Family G}
  {a : B → Density.Rule L Angle} {d n r : ℕ}

theorem equip_at [NeZero n] (he : Central e) (ht : 1 < Nat.card B) (hd : 0 < d)
    (hF : ∀ g, LocalEven ((torus (d*n)).sup F.cell.net) (F.op (d*n) g))
    (hs : ScalarAt e F a (d*n) d n r) :
    ScalarModesAt s F (Prod.snd : L × B → B) (fun g ↦ letters Prod.fst (a g))
      d n (max r (r * 2^(box r).card * Nat.card B)) := by
  obtain ⟨b,v,u,hb,hv,J,p,ha⟩ := hs
  let t := Nat.card B
  let m := (box r).card
  obtain ⟨α,f,hinj,hα,hwin,hmode⟩ := assign hd hb t
  obtain ⟨w,W,K,inst,q,read,hw,hW,hw',h⟩ := supply s b m he
  obtain ⟨v',u',h₁,hv',hu'⟩ := combine hv hw
  have hv0 (g) : LocalEven ((torus (d*n)).sup (b.net F.cell)) (b.product u g) := by
    obtain ⟨U,hU,hU'⟩ := b.target_rep F.cell (fun i hi ↦ (hv i hi).2.2)
    rw [← hU']
    exact hU.1 _
  let p' := withLabel p h hα hwin
  have hu₁ : b.product u' = fun g ↦ b.product u g * W g := by
    funext g
    rw [hu',hw']
  have hv₁ (g) : F.op (d*n) g * b.product v' g = F.op (d*n) g * b.product v g * W g := by
    rw [hv',hw',mul_assoc]
  refine return_to_device (p := p') (f := f) ht hb hF h₁ ?_ ?_
  · rw [hu₁]
    exact with_modes p h hα hwin hv0 hW hinj hmode
  · rw [hu₁]
    simp only [hv₁]
    exact with_monomial p h hα hwin hv0 hW (A := fun g ↦ F.op (d*n) g * b.product v g) ha

theorem equip (he : Central e) (ht : 1 < Nat.card B)
    (hF : Admissible e F) (hs : FixedScalar e F a) :
    ScalarModes s F (Prod.snd : L × B → B) (fun g ↦ letters Prod.fst (a g)) := by
  obtain ⟨d,M,r,hd,hq,h⟩ := hs
  obtain ⟨N,k,hN⟩ := hF
  refine ⟨d,M+N+1,max r (r * 2^(box r).card * Nat.card B),hd,hq,fun n hn ↦ ?_⟩
  let _ : NeZero n := ⟨by omega⟩
  have hl : Compatible F.cell.q N (d*n) :=
    ⟨Nat.mul_pos hd (by omega),(show N ≤ n by omega).trans (Nat.le_mul_of_pos_left n hd),
      dvd_mul_of_dvd_left hq _⟩
  exact equip_at s he ht hd (fun g ↦ ((hN _ hl).1 g).2.local_value) (h n (by omega))

end Onsiteability.Pack
