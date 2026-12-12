import Onsiteability.PairPanel

/-! # A common two-orientation schedule on all controlled edge fields -/

noncomputable section
namespace Onsiteability.PairPanel
open SignWord Density.Texture Face
open scoped Classical

variable {I T : Type} [Fintype I] [AddCommGroup T] [DecidableEq T] [Fintype T]
  {R : Region} {P : Resolution R I} {K : T → Region} {n : Site → Region}
  {L r : ℕ} {x y : T} {f : T → Address} (b : PairPanel P K n L r x y f)
  {a c : I → Texture.Edges T} {A : Finset Site}

def supp (i : Texture.Edge T) := window L r (b.center i.2)
def index (i : Texture.Edge T) := key r i.1 (b.center i.2)

include b in
theorem physical_local (i : Texture.Edge T) : LocalEven (Finset.univ.sup K) (Texture.gate x y f i) := by
  have z (j) : f j ∈ (Finset.univ.sup K).1 :=
    (Finset.le_sup (f := K) (Finset.mem_univ j)).1 (b.mode j)
  exact pair_local (z _) (z _)

include b in
theorem commutes (i : Texture.Edge T) (j : I) : Commute (Texture.gate x y f i).val (P.P j) :=
  commute_external (Prod.disjoint_iff.mp b.split) (b.physical_local i).1 (b.physical_local i).2 (P.mem j)

def gate (a : I → Texture.Edges T) (i : Texture.Edge T) : Gate :=
  ⟨b.supp i,Resolution.binary (b.commutes i) (fun j ↦ a j i)⟩

def program (a : I → Texture.Edges T) := schedule (Face.colors r) b.index (b.gate a)

def Reads (a : I → Texture.Edges T) :=
  ∀ i j l, a j i ≠ a l i → ∃ Z ∈ localAlg ((b.supp i).sup n),
    IsEven Z ∧ P.P j * Z = P.P j ∧ Z * P.P l = 0

def Fits (A : Finset Site) (a : I → Texture.Edges T) :=
  ∀ i, ¬ b.supp i ⊆ A → ∀ j, a j i = 0

theorem valid (h : b.Reads a) :
    ValidCircuit n (torus L) L (layers r) (b.program a) := by
  apply schedule_valid _ _ _ (colors_card _)
  · intro i
    obtain ⟨t,q,m⟩ := window_valid b.pos r (b.center i.2)
    exact ⟨t,q,m,Resolution.binary_local (b.commutes i) _ (b.placed i) (h i)⟩
  intro i j ne e
  have d : i.1 = j.1 := congrArg (fun k : Bool × Site ↦ k.1) e
  exact window_disjoint b.colors (fun v ↦ ne (Prod.ext d (b.inj v)))
    (congrArg (fun k : Bool × Site ↦ k.2) e)

theorem gate_eq (i : Texture.Edge T) (e : ∀ j, a j i = c j i) : b.gate a i = b.gate c i := by
  have y : (fun j ↦ a j i) = (fun j ↦ c j i) := funext e
  rw [gate,gate,y]

theorem supported (h : b.Fits A a) : value (cutoff A (b.program a)) = value (b.program a) :=
  schedule_drop _ _ _ fun i v ↦ Resolution.binary_off (b.commutes i) (h i v)

theorem implement (h : b.Reads a) (s : b.Fits A a) :
    Implemented n A L (layers r) (value (b.program a)) :=
  ⟨_,cutoff_valid (b.valid h) A,b.supported s⟩

end Onsiteability.PairPanel
