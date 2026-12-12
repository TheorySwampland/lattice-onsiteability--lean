import Onsiteability.VertexPrototype

/-!
# The local multiplier and sign law use one table in all volumes

The phase relating two products at a single vertex is unchanged by
translation. The phase of the total product remains separate.
-/

noncomputable section
namespace Onsiteability

theorem Interlaces.on_unit {u v w a : U} {R : Region}
    (p : Interlaces w u v R) (m : a.val ∈ localAlg R) :
    act w (act u a) = act v (act w a) := Subtype.ext (p _ m)

namespace Face

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}

abbrev VertexPhase (B : Type) := B → B → Quad B → Phase

def RuleLaw (s : Section e) (K : Region) (T : G →* U) (V : VertexRule B) (α : VertexPhase B) :=
  (∀ g x, LocalDegree K (V g x).1 (V g x).2) ∧
  ∀ g h x, (V (g*h) x).2 = (V g x).2 * (V h (rotate g⁻¹ x)).2 ∧
    (V (g*h) x).1 = phase (α g h x) *
      ((V g x).1 * act (T (lift s g)) (V h (rotate g⁻¹ x)).1)

def ApplicationLaw (s : Section e) (K : Grid N → Region) (T : G →* U)
    (W : Grid N → U) (V : VertexRule B) (α : VertexPhase B) : Prop :=
  let F := applyRule W V
  let ε := applyDegree V (N := N)
  (∀ g z i, LocalDegree (K i) (F g z i) (ε g z i)) ∧
  ∀ i g h z, ε (g*h) z i = ε g z i * ε h (g⁻¹ • z) i ∧
    F (g*h) z i = phase (α g h (around i z)) *
      (F g z i * act (T (lift s g)) (F h (g⁻¹ • z) i))

namespace Setup
variable (H : Setup S q b C M) (L : Setup S q b C N)

def Law (α : VertexPhase B) :=
  RuleLaw s (vertexNet f.cell D n b r j m B S.start) H.T H.rule α

theorem multiplier (wide : gridWidth r k j ≤ b) (size : vertexSize b r j m ≤ n) :
    ∃! α, H.Law α := by
  have h := H.four wide size
  have l (g k z) := (h.2.2.1 S.start g k z).2
  choose α a using fun g k z ↦ (l g k z).exists
  refine ⟨α,⟨h.2.1 S.start,fun g k z ↦ ⟨(h.2.2.1 S.start g k z).1,a g k z⟩⟩,?_⟩
  intro γ hγ
  funext g k z
  exact (l g k z).unique (hγ.2 g k z).2 (a g k z)

theorem applied_law (hq : RegularCopy e q) (size : vertexSize b r j m ≤ n)
    {α : VertexPhase B} (p : H.Law α) :
    ApplicationLaw s (vertexNet f.cell D n b r j m B) L.T L.W H.rule α := by
  have a := (vertex_lengths size).2.2.1
  constructor
  · intro g z i
    have h := L.corner_index a i
    exact (p.1 _ _).transport (Cut.preserves_even h.1) h.2.1
  intro i g k z
  refine ⟨(p.2 g k (around i z)).1,?_⟩
  have t := H.linked_reference L hq a i (lift s g)
  have e := t.on_unit (p.1 k (rotate g⁻¹ (around i z))).1
  dsimp only [applyRule]
  rw [around_smul,(p.2 g k (around i z)).2,phase_act phase phase_central,act_mul,e]

end Setup
end Face
end Onsiteability
