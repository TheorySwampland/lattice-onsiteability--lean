import Onsiteability.ScalarModes

/-!
# The image criterion implies stable onsiteability in a scalar model

One period accommodates the primitive, the edge circuit and the scalar
correction. All bounds precede all volumes. The final conclusion is equality
of the original unitaries, including their characters, in StablyOnsite.
-/

noncomputable section
namespace Onsiteability.Texture
open Density Density.Texture

variable {G B L : Type} [Group G] [Group B] [Fintype B] [MulAction B L]
  {e : Extension G B} {s : Section e} {F : Family G} {q : L → B}
  {a : B → Density.Rule L Angle} {χ : B → B → Bit}

theorem scalar_modes_sufficient (h : Admissible e F) (hs : ScalarModes s F q a)
    (hq : ∀ g u, q (g • u) = g * q u) (hχ : OddEndpoint.Closed χ)
    (hc : StrongTrivial (fun g ↦ a g + density s q χ g)) : StablyOnsite e F := by
  obtain ⟨d,M,r,hd,hqd,hF⟩ := hs
  obtain ⟨z,u,v,c,hl,hz⟩ := hc
  obtain ⟨f,hf⟩ := periodic_primitive q hq hl hz
  obtain ⟨k,hk⟩ := bounded_support f
  let N := Fintype.card B
  let P := 2*(r+d*k)+1
  let Q := 2*(r+d*2)+1
  let t := max r (coloringBound (r+d*k))
  have hn : 0 < N := Fintype.card_pos
  have hp : 0 < P := Nat.succ_pos _
  have hq' : 0 < Q := Nat.succ_pos _
  have hdn := Nat.mul_pos hd hn
  apply (scalar_lift h).mp
  refine ⟨d*N*P*Q,d*max M 2,t+depth d r,Nat.mul_pos (Nat.mul_pos hdn hp) hq',
    dvd_trans hqd (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _)
      (dvd_mul_right _ _))),fun L hL ↦ ?_⟩
  have hP : P ∣ L := dvd_trans (dvd_mul_left _ _)
    (dvd_trans (dvd_mul_right _ _) hL.2.2)
  have hQ : Q ∣ L := dvd_trans (dvd_mul_left _ _) hL.2.2
  obtain ⟨n,hsize⟩ := (dvd_trans (dvd_mul_right _ _)
    (dvd_trans (dvd_mul_right _ _) hL.2.2) : d*N ∣ L)
  have he : L = d*(N*n) := hsize.trans (Nat.mul_assoc ..)
  have hm : max M 2 ≤ N*n := Nat.le_of_mul_le_mul_left (he ▸ hL.2.1) hd
  rw [he] at hP hQ ⊢
  exact (hF _ ((le_max_left ..).trans hm)).onsite hq hχ hk (hf n) (he ▸ hL.1)
    hd hn ((le_max_right ..).trans hm) hQ hP (le_max_left ..) (le_max_right ..)

/-- Strong class in the image of T_ω. Equality is required only modulo a
constant scalar three-cochain coboundary. No vanishing of the scalar class
itself is needed. -/
theorem image_sufficient (he : Central e) (h : Admissible e F) (hs : ScalarModes s F q a)
    (hq : ∀ g u, q (g • u) = g * q u) (hχ : OddEndpoint.Closed χ) (o : L)
    {z : B → Angle} {a₁ a₂ : B → B → Density.Rule L Angle}
    {c : B → B → B → Density.Rule L Angle} (hl : Lifts (recenter a z) a₁ a₂ c)
    (hm : ∃ u, ∀ g h k l, strong o c g h k l -
      Additive.ofMul (OddEndpoint.correction s χ g h k l) = d₃ trivial u g h k l) :
    StablyOnsite e F :=
  scalar_modes_sufficient h hs hq hχ ((cancel_iff s q hq he hχ o hl).mpr hm)

end Onsiteability.Texture
