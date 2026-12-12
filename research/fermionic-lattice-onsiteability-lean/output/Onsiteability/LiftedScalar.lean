import Onsiteability.LiftedDegree

/-! # Evaluating the original fourth operator on columns in the working basis -/

noncomputable section
namespace Onsiteability

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {s : Section e} {Z : G →* U} {Y : B → U} {R T : Region}
variable {A : Finset Site} {n m : Site → Region} {j k r : ℕ} {w : U}
variable {f : Family G} {D : Disk} {b : Cut} {C : B → B → Circuit}
variable {I : Arc} {i : IntervalChoice B} {u : Restriction B}
open Density Density.Texture Plaquette
variable {L : Type} [MulAction B L] {d : ℕ}
  {v : B → Density.Rule L Angle} {a a' t t' : B → B → Density.Rule L Angle}
  {c : B → B → B → Density.Rule L Angle}

theorem act_inj (w : U) : Function.Injective (act w) := by
  intro x y h
  simpa only [act_act,inv_mul_cancel,one_act] using congrArg (act w⁻¹) h

def Plaquette.ScalarRead (Y : B → U) (C H : B → B → U) (P Q : B → B → B → U)
    (d : ℕ) (a t : B → B → Density.Rule L Angle)
    (c : B → B → B → Density.Rule L Angle) : Prop :=
  ∃ (M : Finset Point) (l : ℤ) (n : ℕ), Spans M l n ∧
  ∃ (T : Region) (J : Type) (_ : Fintype J) (p : Resolution T J) (x : J → Config L),
    Shifts p x Y ∧
    (∀ g h, Values p x (C g h) (arcAngle M d a t g h)) ∧
    (∀ g h, Diagonal p x (H g h)) ∧
    ∀ g h k, Values p x (P g h k) (fun y ↦ -endpoint d (pole l) c g h k y) ∧
      Values p x (Q g h k) (endpoint d (pole (l+n)) c g h k)

theorem IntervalChoice.Factors.read_scalar (hi : i.Factors u D r I f.cell)
    (hu : u.Agrees D r f s) (h : Disjoint (u.cut.inside.sup (u.cut.net D r f.cell)) T)
    (q : Onsite e T Z)
    (caps : ∀ g h k, LocalEven (u.cut.endRegion D r f.cell I.start) (i.gammaL g h k) ∧
      LocalEven (u.cut.endRegion D r f.cell (I.start+I.length)) (i.gammaR g h k))
    (r₀ : ScalarRead (raisedLift s w u.disk Z) (pairIn w (i.interval u D r I))
      (pairIn w i.leftPart) (tripleIn w i.gammaL) (tripleIn w i.gammaR) d a t c)
    (bl : Density.BlockLift d v a t c) (l : Lifts v a' t' c) (o : L) :
    i.EvenAssociators u D r I f.cell ∧ (∀ g h k j, i.deltaL u D r I g h k j = 1) ∧
      ∀ g h k j, i.four u D r I g h k j = phase (-strong o c g h k j).toMul := by
  obtain ⟨M,b,n,e,T,J,_,p,x,y,f,r,t⟩ := r₀
  have m := fun g h ↦ (f g h).diagonal
  obtain ⟨z,_,k⟩ := hi.raised_laws hu h q w (fun g h k ↦ (caps g h k).1)
  refine ⟨fun g h' j ↦ ⟨act_inj w ?_,caps g h' j⟩,fun g i j l ↦ act_inj w ?_,
    fun g i j u ↦ act_inj w ?_⟩
  · rw [← hi.raised_gamma h q,act_mul]
    exact Plaquette.gamma_factors bl e y f g h' j (t g h' j).1 (t g h' j).2
  · rw [← z,act_one]
    exact discrepancy y m r g i j l
  rw [← k,Pentagon.act_comm (phase_central _ w).symm]
  exact four_operator l o y m r (fun g h k ↦ (t g h k).1) g i j u

end Onsiteability
