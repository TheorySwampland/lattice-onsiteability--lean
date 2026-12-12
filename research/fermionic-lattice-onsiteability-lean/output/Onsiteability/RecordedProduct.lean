import Onsiteability.SiteTensor

/-! # Input and output products with the three local auxiliary factors -/

noncomputable section
namespace Onsiteability.Face
open Tangent

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}

def Products (e : Extension G B) (f : Family G) (D L : ℕ) (A T : G → U) : Prop :=
  ∃ v w : Site → G →* U, Based e (torus L) (spare D B) v ∧
    Based e (torus L) (recorded f.cell D B) w ∧
    (∀ g, A g = stabilized f L v g) ∧ ∀ g, T g = onsiteProduct (torus L).toList w g

variable {I : Type} [Fintype I] [Fintype B]

theorem Setup.products (L : Setup S q b C N) (hq : RegularCopy e q)
    (p : Letters e (2*n*N) I) : Products e f D (2*n*N)
      (fun g ↦ L.A g * p.action g) (fun g ↦ L.T g * p.action g) := by
  let K := torus (2*n*N)
  have va : Based e K (Carrier.net D) L.mesh.aux := L.mesh.data.1
  have vt : Based e K (enlarged f.cell D) L.mesh.ref := L.mesh.data.2.1
  have u : Based e K (RegularNet.slot B 2) q := fun x _ ↦ hq.1 x
  have l : Based e K (register B) p.site := fun x _ ↦ p.onsite x
  obtain ⟨v,hv,y⟩ := va.pair u ((Carrier.geometric D).join (RegularNet.geometric B 2))
    (fun x ↦ (balanced_fresh f.cell D B x x).mono_left le_sup_right)
  obtain ⟨w,hw,z⟩ := vt.pair u (balanced_geo f.cell D B) (fun x ↦ balanced_fresh f.cell D B x x)
  obtain ⟨v',hv',y'⟩ := hv.pair l (spare_geo D B) (fun x ↦
    (register_fresh f.cell D B x x).mono_left (sup_le_sup le_sup_right le_rfl))
  obtain ⟨w',hw',z'⟩ := hw.pair l (recorded_geo f.cell D B) (fun x ↦ register_fresh f.cell D B x x)
  refine ⟨v',w',hv',hw',fun g ↦ ?_,fun g ↦ ?_⟩
  · dsimp only
    rw [L.pad.input_eq,(L.mesh.input g).1,L.pad.product,p.product,stabilized,stabilized,
      y' g,y g]
    simp only [K,mul_assoc]
  · dsimp only
    rw [L.pad.ref_eq,L.mesh.ref_product,L.pad.product,p.product,z' g,z g]

end Onsiteability.Face
