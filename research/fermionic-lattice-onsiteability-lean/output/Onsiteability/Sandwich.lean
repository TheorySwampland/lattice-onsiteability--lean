import Onsiteability.ResetList

/-! # Moving a two-sided product through one physical window -/

noncomputable section
namespace Onsiteability.Face.Reset
open Density Interaction Texture

variable {M N s r t a : ℕ} [NeZero M] [NeZero N] {i : Square M} {j : Square N}
  {α I J : Type} [Fintype α] {net : Site → Region}
variable {e : Square N × α ≃ J} {f : Square M × α ≃ I} {w A B : U}

def PairAt (net : Site → Region) (s r : ℕ) (i : Square M) (j : Square N) (w A B : U) :=
  LocalEven (region net s r i) A ∧ LocalEven (region net s r j) B ∧ act w A = B

def Translated (e : Square M × α ≃ I) (f : Square N × α ≃ J) (i : Square M) (j : Square N)
    (r : ℕ) (w : U) (u : I → U) (v : J → U) :=
  ∀ z ∈ box r, ∀ k, act w (u (e (i + reduce M z,k))) = v (f (j + reduce N z,k))

variable {u u' : I → U} {v v' : J → U}

omit [NeZero M] [NeZero N] in
theorem Translated.move (h : Translated f e i j r w u v) :
    act w ((entries f i r).map u).prod = ((entries e j r).map v).prod :=
  Parallel.move_list (fun x _ ↦ h _ x.1.property x.2)

theorem BoundedLayer.trim (g : Geometric net) (ps : 0 < s) (p : 2*(r+3) < N)
    (h : BoundedLayer net s e v) (k : BoundedLayer net s e v')
    (d : Unchanged e j (r+3) v v') (l : LocalEven (region net s r j) B)
    {S : Finset J} (a : ∀ j, j ∈ S) :
    Parallel.over S v * B * (Parallel.over S v')⁻¹ =
      ((entries e j (r+3)).map v).prod * B * ((entries e j (r+3)).map v').prod⁻¹ ∧
    LocalEven (region net s (r+6) j) (Parallel.over S v * B * (Parallel.over S v')⁻¹) := by
  have q := Parallel.trim (A := B) (entries_nodup e j p) (fun x _ ↦ a x)
    (fun i _ j _ ↦ h.2 i j) (fun i _ j _ ↦ k.2 i j) (fun i _ b ↦ by
      have z := mt entry_iff.mpr b
      exact ⟨d i z,(h.1 i).commute l (Prod.disjoint_iff.mp (away g ps z).symm)⟩)
  refine ⟨q,?_⟩
  rw [q]
  exact ((h.inside_list j r).mul (l.mono (Finset.sup_mono (mono _ _ (by omega))))).mul
    (k.inside_list j r).inv

theorem PairAt.parallel (h : PairAt net s r i j w A B) (g : Geometric net) (ps : 0 < s)
    (p : 2*(r+3) < M) (q : 2*(r+3) < N)
    {S : Finset I} {T : Finset J} (a : ∀ k, k ∈ S) (b : ∀ k, k ∈ T)
    (x : BoundedLayer net s f u) (x' : BoundedLayer net s f u')
    (y : BoundedLayer net s e v) (y' : BoundedLayer net s e v')
    (m : Unchanged f i (r+3) u u') (n : Unchanged e j (r+3) v v')
    (l : Translated f e i j (r+3) w u v) (k : Translated f e i j (r+3) w u' v') :
    PairAt net s (r+6) i j w (Parallel.over S u * A * (Parallel.over S u')⁻¹)
      (Parallel.over T v * B * (Parallel.over T v')⁻¹) := by
  obtain ⟨d,t⟩ := x.trim g ps p x' m h.1 a
  obtain ⟨z,o⟩ := y.trim g ps q y' n h.2.1 b
  refine ⟨t,o,?_⟩
  rw [d,z,act_mul,act_mul,Pentagon.act_inv,l.move,k.move,h.2.2]

end Onsiteability.Face.Reset
