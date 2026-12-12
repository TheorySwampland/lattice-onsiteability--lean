import Onsiteability.QuantumStage

/-! # From the scalar image test to a finite rule for the last circuit -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable [Fintype B] {d : ℕ} [NeZero d] {V : VertexRule B} {α : VertexPhase B}
  {u t : Bits B} {F : B → Density.Rule (Grid d → B) Angle}

omit [NeZero d] [Fintype B] in
theorem paired_cancel (he : Central e) (o : Grid d → B)
    {z : B → Angle} {a b : B → B → Density.Rule (Grid d → B) Angle}
    {c : B → B → B → Density.Rule (Grid d → B) Angle}
    (l : Lifts (recenter F z) a b c) (im : InImage s (strong o c)) :
    ∃ χ, OddEndpoint.Closed χ ∧ StrongTrivial (fun g ↦ paired d F g +
      density s (Prod.snd : PairAlphabet d B → B) χ g) := by
  obtain ⟨χ,hχ,u,w⟩ := im
  have p (g : B) (i : PairAlphabet d B) : (g • i).1 = g • i.1 := rfl
  have t := l.letters_map Prod.fst p
  refine ⟨χ,hχ,(cancel_iff s Prod.snd (fun _ _ ↦ rfl) he hχ (o,1) t).mpr
    ⟨u,fun g h k l ↦ ?_⟩⟩
  rw [strong_letters Prod.fst p]
  exact w g h k l

def FinalRule (s : Section e) (d : ℕ) (F : B → Density.Rule (Grid d → B) Angle)
    (χ : B → B → Bit) (z : B → Angle) (f : Density.Rule (PairAlphabet d B) Angle) : Prop :=
  let m := Fintype.card B
  ∀ n x, Periodic (m*n) x → ∀ g, total (m*n) x
    (recenter (fun g ↦ paired d F g + density s Prod.snd χ g) z g) =
    blocked m n (g • x) f - blocked m n x f

theorem DensityTail.final_rule (h : DensityTail s S q b C V α u t d F)
    (he : Central e) (o : Grid d → B)
    (im : ∀ z a b c, Lifts (recenter F z) a b c → InImage s (strong o c)) :
    ∃ χ z f, OddEndpoint.Closed χ ∧ FinalRule s d F χ z f := by
  obtain ⟨z,a,b,c,l⟩ := h.laws.lifts o
  obtain ⟨χ,hχ,y,x,v,u,p,r⟩ := paired_cancel he o l (im _ _ _ _ l)
  obtain ⟨f,hf⟩ := periodic_primitive (Prod.snd : PairAlphabet d B → B) (fun _ _ ↦ rfl) p r
  exact ⟨χ,y,f,hχ,hf⟩

variable {χ : B → B → Bit} {z : B → Angle} {g : Density.Rule (PairAlphabet d B) Angle}
  {l : ℕ}

theorem FinalRule.realize (y : FinalRule s d F χ z g) (hχ : OddEndpoint.Closed χ)
    (hg : ∀ x y : Config (PairAlphabet d B), (∀ j ∈ box l, x j = y j) → evaluate x g = evaluate y g)
    (pn : 0 < n) (hN : 2 ≤ Fintype.card B*N)
    {net : Site → Region} {A T : G → U}
    (w : Texture.Stage s (Prod.snd : PairAlphabet d B → B) net
      (2*n*(d*(Fintype.card B*N))) (2*n*d) (Fintype.card B*N) (2*n*d) A T (paired d F))
    (e : 2*(2*n*d+2*n*d*2)+1 ∣ 2*n*(d*(Fintype.card B*N)))
    (p : 2*(2*n*d+2*n*d*l)+1 ∣ 2*n*(d*(Fintype.card B*N))) :
    let L := 2*n*(d*(Fintype.card B*N))
    ∃ C : Circuit, ValidCircuit net (torus L) L (Texture.finalCost (2*n*d) (2*n*d) l) C ∧
      ∀ x, ∃ a : Angle, (value C)⁻¹ * A x * ((value C)⁻¹)⁻¹ = phase a.toMul * T x :=
  w.correct (N := Fintype.card B) (n := N) (Nat.mul_assoc _ _ _).symm
    (fun _ _ ↦ rfl) hχ hg (y N) (Nat.mul_pos (by positivity) (NeZero.pos d)) Fintype.card_pos hN e p

end Onsiteability.Face
