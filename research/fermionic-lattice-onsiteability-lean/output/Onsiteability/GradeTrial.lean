import Onsiteability.TargetSplit

/-! # A physical degree experiment read in a basis including the exterior product -/

noncomputable section
namespace Onsiteability
open Cut
open scoped Classical
variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {n t : Site → Region} {A T : Finset Site} {Z : G → U} {Y : B → U}
  {V V' : G →* U} {w a : U} {R S : Region} {L r j k l m : ℕ} {b : Blocking L}
  {f : Family G} {D : Disk} {U₀ : Site → G →* U} {W : Circuit} {I : Arc}
  {P H Q : B → B → U}
open Plaquette Density.Texture
variable {d q : ℕ} {c : B → B → Bits B} {z : G →* U} {x : ℝ}

def GradeTrial (s : Section e) (f : Family G) (d : ℕ) (c : B → B → Bits B)
    (D : Disk) (r : ℕ) (I : Arc) :=
  ∃ (u : Restriction B) (i : IntervalChoice B), u.Agrees D r f s ∧ u.BoundaryValid D r f s ∧
    i.Factors u D r I f.cell ∧
    ∃ (T : Region) (Z : G →* U) (w : U) (R S : Region),
      Disjoint (u.cut.inside.sup (u.cut.net D r f.cell)) T ∧ Onsite e T Z ∧
      Preserves w ∧ Disjoint R S ∧ Carries w (u.cut.capRegion D r f.cell I.start) R ∧
      Carries w (u.cut.capRegion D r f.cell (I.start+I.length)) S ∧
      GradeRead (raisedLift s w u.disk Z) (pairIn w (i.interval u D r I)) R d c

theorem GradeTrial.cofinal
    (tests : ∀ r₀ : ℕ, ∃ r ≥ r₀, ∀ n ≥ r, ∃ (D : Disk) (A : Arc),
      D.Large n ∧ D.Long n A ∧ GradeTrial s f d c D r A) :
    GradeDisks s f d c := by
  intro r₀
  obtain ⟨r,hr,h⟩ := tests r₀
  refine ⟨r,hr,fun n hn ↦ ?_⟩
  obtain ⟨D,A,l,t,u,i,b,v,w,q⟩ := h n hn
  exact ⟨D,u,A,i,l,b,v,t,w,q⟩

theorem Blocking.TestFrame.unpacked_cap (h : b.TestFrame e f U₀ D W r j k)
    (back : ∀ i ∈ b.inside D, Carries w⁻¹ (b.net f.cell i) (n i))
    (le : (patch (b.inside D) ((b.cut D).capSites D (bufferNat (margin r)) x) (j*j)).sup n ≤ R) :
    Carries (w⁻¹ * value (cutoff (b.inside D) W)) ((b.cut D).capRegion D (margin r) f.cell x) R := by
  have geo := b.net_geometric f.cell
  have tr := (diskQCA_of_circuit geo h.cut).both
  have f₀ := Bidirectional.carries_patch (b := b.cut D) tr geo
    (show (b.cut D).capSites D (bufferNat (margin r)) x ⊆ (b.cut D).inside from
      Finset.inter_subset_left) (n := (b.cut D).net D (margin r) f.cell)
    (fun i _ ↦ b.cut_net_le f.cell D i) le_rfl
  intro X hx
  rw [conjugate_mul]
  exact localAlg_mono le (Carries.aggregate (fun i hi ↦ back i (mem_patch.mp hi).1) _ (f₀ _ hx))

theorem split_raised {X : B → U}
    (inside : raisedLift s a X z = fun g ↦ act w (Y g) * V (lift s g))
    (outside : ∀ g, act w (Z g) = V g * V' g)
    (move : ∀ g, Commute a (V' g)) (cc : ∀ g h, Commute (z g) (V' h)) :
    raisedLift s (w⁻¹*a) X (pairRep z V' cc) = fun g ↦ Y g * Z (lift s g) := by
  funext g
  have eq := congrFun inside g
  change act a (X g * z (lift s g)) = act w (Y g) * V (lift s g) at eq
  change act (w⁻¹*a) (X g * (z (lift s g) * V' (lift s g))) = _
  rw [← mul_assoc,← act_act,act_mul a,eq,Pentagon.act_comm (move _),mul_assoc,← outside,
    ← act_mul,act_act,inv_mul_cancel,one_act]

end Onsiteability
