import Onsiteability.ScalarLayout

/-! # Data from a finite-volume calculation shared by both disk tests -/

noncomputable section
namespace Onsiteability
open Density Plaquette

variable {G B L I : Type} [Group G] [Group B] [MulAction B L] [Fintype I]
  {e : Extension G B} {s : Section e} {f : Family G} {V : G →* U}
  {N j k r m q d a₀ h₀ z₀ : ℕ} {b : Blocking N} {D : Disk} {A : Arc} {t : ℝ}
  {U₀ : Site → G →* U} {W : Circuit}
  {R : Region} {p : Resolution R I} {x : I → Config L}
  {M : Finset Point} {l : ℤ} {n : ℕ} {v : B → Density.Rule L Angle}
  {a y : B → B → Density.Rule L Angle} {c : B → B → B → Density.Rule L Angle}

structure Blocking.TestFrame (e : Extension G B) (f : Family G) (b : Blocking N)
    (U₀ : Site → G →* U) (D : Disk) (W : Circuit) (r j k : ℕ) : Prop where
  large : D.Large (margin r)
  fit : FitsDisk D N r
  bounded : b.Bounded r
  aux : ∀ x ∈ b.anchor, Onsite e (b.auxiliary x) (U₀ x)
  phys : ∀ g, ValidCircuit f.cell.net (torus N) N k (f.volume N g)
  plane : ∀ g X, X ∈ localAlg ((D.core (margin r)).sup f.cell.net) →
    PlaneValue f g X (conjugate (f.op N g) X)
  basis : ValidCircuit (b.net f.cell) (torus N) N j W
  room : j+(k+1) ≤ r

def Blocking.CoreAction (s : Section e) (f : Family G) (b : Blocking N)
    (U₀ : Site → G →* U) (D : Disk) (W : Circuit) (r j : ℕ) (Y : B → U) :=
  ∀ g X, X ∈ localAlg ((patch (b.inside D) (D.core (margin r)) (j*j)).sup (b.net f.cell)) →
    conjugate (Y g) X = conjugate (act (value W) (f.op N (lift s g) * b.product U₀ (lift s g))) X

theorem Blocking.TestFrame.cut (h : b.TestFrame e f U₀ D W r j k) :
    ValidCircuit (b.net f.cell) (b.inside D) 0 j (cutoff (b.inside D) W) :=
  h.fit.cut (b.inside_subset D) h.basis ((Nat.le_add_right j _).trans h.room)

theorem Blocking.TestFrame.cap (h : b.TestFrame e f U₀ D W r j k) {u : U}
    (hm : m+8*(j*j) ≤ margin r)
    (a : LocalEven (((b.cut D).capSites D m t).sup (b.net f.cell)) u) :
    LocalEven ((b.cut D).endRegion D (margin r) f.cell t)
      (act (value (cutoff (b.inside D) W))⁻¹ u) :=
  Blocking.cap_even h.large hm h.cut a

def ScalarTrial (s : Section e) (f : Family G) (d : ℕ) (a y : B → B → Density.Rule L Angle)
    (c : B → B → B → Density.Rule L Angle) (D : Disk) (r : ℕ) (A : Arc) :=
  ∃ (u : Restriction B) (i : IntervalChoice B), u.Agrees D r f s ∧ u.BoundaryValid D r f s ∧
    i.Factors u D r A f.cell ∧ ∃ (T : Region) (Z : G →* U) (w : U),
      Disjoint (u.cut.inside.sup (u.cut.net D r f.cell)) T ∧ Onsite e T Z ∧
      (∀ g h k, LocalEven (u.cut.endRegion D r f.cell A.start) (i.gammaL g h k) ∧
        LocalEven (u.cut.endRegion D r f.cell (A.start+A.length)) (i.gammaR g h k)) ∧
      ScalarRead (raisedLift s w u.disk Z) (pairIn w (i.interval u D r A))
        (pairIn w i.leftPart) (tripleIn w i.gammaL) (tripleIn w i.gammaR) d a y c

omit [Group B] [MulAction B L] in
theorem triple_back (w : U) (F : B → B → B → U) : tripleIn w (tripleIn w⁻¹ F) = F := by
  funext g h k
  simp only [tripleIn,act_act,mul_inv_cancel,one_act]

theorem ScalarTrial.cofinal
    (tests : ∀ r₀ : ℕ, ∃ r ≥ r₀, ∀ n ≥ r, ∃ (D : Disk) (A : Arc),
      D.Large n ∧ D.Long n A ∧ ScalarTrial s f d a y c D r A) :
    ScalarDisks s f d a y c := by
  intro r₀
  obtain ⟨r,hr,h⟩ := tests r₀
  refine ⟨r,hr,fun n hn ↦ ?_⟩
  obtain ⟨D,A,l,t,u,i,b,v,w,q⟩ := h n hn
  exact ⟨D,u,A,i,l,b,v,t,w,q⟩

end Onsiteability
