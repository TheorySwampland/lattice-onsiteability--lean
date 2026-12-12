import Onsiteability.FaceProduct

/-! # Unit flow of the full group multiplication defect in equation (7) -/

noncomputable section
namespace Onsiteability.Face
open Tangent

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {L n m D r : ℕ} {S : B → U} {V : G →* U}
  {ρ : B → ℚ} {j : B → B → ℚ} {pn : 0 < n}

theorem unit_flow (he : Central e) (hn : threshold (bufferNat (r+1)) ≤ n)
    (hr : 3*m*(3*m) ≤ r) (v : f.Gates s L m (square n))
    (a : Onsite e ((square n).sup (Carrier.net D)) V)
    (b : ∀ g, DiskQCA (Carrier.net D) (square n) 0 (V g))
    (z : ∀ g, RimRealizes (Carrier.geometric D) pn 3 (S g) (ρ g))
    (t : ∀ g k, (boundary n r f.cell pn).Reads (f.theta s L (square n) g k) (buffer r/10) (j g k))
    (law : ∀ g k, ρ g * ρ k * j g k = ρ (g*k)) (g k : G) :
    (belt n (r+1) (f.cell.geometric.join (Carrier.geometric D)) pn).Reads
      (fault (onSquare s f L n D V S) g k) (6*width r) 1 := by
  have ct := Carrier.geometric D
  have gt := f.cell.geometric.join ct
  let Z := belt n (r+1) gt pn
  have pos : 0 ≤ width r := by linarith [width_low r]
  have room : 48*width r ≤ Z.period := by
    change 48*width r ≤ (disk n).circumference
    linarith [width_room hn]
  let x := e.rightHom g
  let y := e.rightHom k
  have q : Bidirectional Z.n (square n) 0 (V (lift s x)) :=
    (b (lift s x)).both.extend ct gt (fun _ ↦ le_sup_right) (Finset.Subset.refl _)
  obtain ⟨v₁,v₂⟩ := CircleNet.stationary (s := Z) q gt Finset.sdiff_subset pos
  have θ := physical_reading ct hn hr (t x y) (Family.theta_range v x y)
  have w (u : B) := (z u).common hn f.cell
  rw [square_fault he v a b (rim_motion z)]
  exact (w x).correct (w y) θ (w (x*y)) v₁ v₂ q.localEven.2 pos room (law x y)

end Onsiteability.Face
