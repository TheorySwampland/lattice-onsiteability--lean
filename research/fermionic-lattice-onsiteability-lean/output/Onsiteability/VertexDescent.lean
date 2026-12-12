import Onsiteability.VertexDensity

/-!
# The parity descent obtained from the actual family of vertex operators

No vanishing of the newly computed degree-three class is assumed in
the extraction of the spatial lifts or its cocycle. The primitive
below is conditional on vanishing of that very class.
-/

noncomputable section
namespace Onsiteability.Face
open Density
open Density.Texture

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}

theorem Setup.degree_laws (H : Setup S q b C M) {α : VertexPhase B} (l : H.Law α)
    (tail : ∀ N ≥ M, ∃ L : Setup S q b C N, L.Uses H.rule α) :
    Degree.Laws (inputBits H.rule) := by
  refine ⟨RuleLaw.input_closed l,M,fun n hn x hx g ↦ ?_⟩
  obtain ⟨_,u⟩ := tail n hn
  rw [total_input H.rule g hx,(u.2.2 g _).2.1,toAdd_one]

def Removable (V : VertexRule B) : Prop :=
  let N := Nat.card B
  ∃ u v : Bits B, ∀ g, square (move ex) (move ey) N (inputBits V g) =
    d₀ pull (div (move ex ^ N) (move ey ^ N) u v) g

def Descent (V : VertexRule B) : Prop :=
  let d := inputBits V
  Degree.Laws d ∧
  ∃ a b c, Degree.Lifts d a b c ∧
    (∀ g h k, d₂ pull c g h k = const B (Degree.strong 1 c g h k)) ∧
    (∀ g h k t, d₃ Density.trivial (Degree.strong 1 c) g h k t = 0) ∧
    (∀ a' b' c', Degree.Lifts d a' b' c' → (Degree.StrongZero c ↔ Degree.StrongZero c')) ∧
    (Degree.StrongZero c ↔ ∃ t, ∀ g h k, Degree.strong 1 c g h k = d₂ Density.trivial t g h k) ∧
    (Degree.StrongZero c → Removable V)

theorem vertex_descent [Finite B] {V : VertexRule B} (l : Degree.Laws (inputBits V)) :
    Descent V := by
  obtain ⟨a,b,c,u⟩ := l.lifts 1
  refine ⟨l,a,b,c,u,u.constant 1,u.cocycle 1,fun _ _ _ z ↦ u.strongZero_congr 1 z,u.test 1,?_⟩
  intro h
  let _ := Fintype.ofFinite B
  have p := Degree.primitive (id : B → B) u h (fun _ _ ↦ rfl)
  simpa only [Removable,Nat.card_eq_fintype_card] using p

end Onsiteability.Face
