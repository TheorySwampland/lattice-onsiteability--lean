import Onsiteability.FourScore

/-! # Reading a fourth class from one actual interval and its own half -/

noncomputable section
namespace Onsiteability
open Density Plaquette OddEndpoint

variable {G B L : Type} [Group G] [Group B] [MulAction B L]
  {e : Extension G B} {s : Section e} {f : Family G}
  {v : B → Density.Rule L Angle} {a b a' b' : B → B → Density.Rule L Angle}
  {c : B → B → B → Density.Rule L Angle} {t : IntervalChoice B}
  {u : Restriction B} {D : Disk} {r d : ℕ} {I : Arc} {m : Cell}

def IntervalChoice.ScalarColumns (t : IntervalChoice B) (u : Restriction B) (D : Disk)
    (r : ℕ) (I : Arc) (m : Cell) (d : ℕ) (a b : B → B → Density.Rule L Angle)
    (c : B → B → B → Density.Rule L Angle) : Prop :=
  ∃ (M : Finset Point) (l : ℤ) (n : ℕ), Spans M l n ∧
  ∃ (T : Region) (J : Type) (_ : Fintype J) (p : Resolution T J) (x : J → Config L),
    Shifts p x u.disk ∧
    (∀ g h, Values p x (t.interval u D r I g h) (arcAngle M d a b g h)) ∧
    (∀ g h, Diagonal p x (t.leftPart g h)) ∧
    ∀ g h k,
      Values p x (t.gammaL g h k) (fun y ↦ -endpoint d (pole l) c g h k y) ∧
      Values p x (t.gammaR g h k) (endpoint d (pole (l+n)) c g h k) ∧
      LocalEven (u.cut.endRegion D r m I.start) (t.gammaL g h k) ∧
      LocalEven (u.cut.endRegion D r m (I.start + I.length)) (t.gammaR g h k)

theorem IntervalChoice.ScalarColumns.measure (h : t.ScalarColumns u D r I m d a b c)
    (w : Density.BlockLift d v a b c) (z : Lifts v a' b' c) (o : L) :
    t.EvenAssociators u D r I m ∧ (∀ g i j k, t.deltaL u D r I g i j k = 1) ∧
      ∀ g i j k, t.four u D r I g i j k = phase (-strong o c g i j k).toMul := by
  obtain ⟨M,l,n,q,T,J,_,p,x,y,f,r,s⟩ := h
  have e := fun g h ↦ (f g h).diagonal
  refine ⟨fun g h k ↦ ?_,discrepancy y e r,four_operator z o y e r (fun g h k ↦ (s g h k).1)⟩
  obtain ⟨a,b,c⟩ := s g h k
  exact ⟨Plaquette.gamma_factors w q y f g h k a b,c⟩

theorem InImage.of_negative_measurement {κ : B → B → B → B → Angle}
    (a : ∀ g h k l, t.four u D r I g h k l = phase (-κ g h k l).toMul)
    (b : ∃ χ : B → B → Bit, Closed χ ∧ ∃ z : B → B → B → Phase, ∀ g h k l,
      t.four u D r I g h k l * phase (correction s χ g h k l) = phase (d3 z g h k l)) :
    InImage s κ := by
  obtain ⟨χ,h,z,w⟩ := b
  refine ⟨χ,h,fun i j k ↦ -Additive.ofMul (z i j k),fun g h k l ↦ ?_⟩
  have y := w g h k l
  rw [a,← map_mul] at y
  have m := congrArg Additive.ofMul (phase_injective y)
  simp only [d3,ofMul_mul,ofMul_inv,ofMul_toMul] at m
  calc
    _ = -(-κ g h k l + Additive.ofMul (correction s χ g h k l)) := by abel
    _ = _ := by rw [m]; simp only [d₃,Density.trivial,end_id]; abel

end Onsiteability
