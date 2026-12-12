import Onsiteability.WindowSchedule
import Onsiteability.PackWitness

/-! # Coherent quantum schedules for the face and open-edge controls -/

noncomputable section
namespace Onsiteability
open SignWord

def Executes {B I : Type} [Fintype I] {net : Site → Region} {L s m l : ℕ}
    (P : Readout B I net L s m l) (r : ℕ) (F : I → U) : Prop :=
  ∃ C, ValidCircuit net (torus L) L r C ∧ ∀ i, OnColumn (P.P i) (value C) (F i)

theorem Executes.mul {B I : Type} [Fintype I] {net : Site → Region} {L s m l r k : ℕ}
    {P : Readout B I net L s m l} {F H : I → U} (a : Executes P r F) (b : Executes P k H)
    (h : ∀ i, Commute (H i).val (P.P i)) : Executes P (r+k) (fun i ↦ F i * H i) := by
  obtain ⟨C,c,e⟩ := a
  obtain ⟨D,d,t⟩ := b
  refine ⟨C++D,c.chain d,fun i ↦ ?_⟩
  rw [value_append]
  exact ((t i).left _).trans ((e i).right _ (h i))

namespace Face
open Tangent
open scoped Classical

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}
variable {S : Mesh s f D j r k m pn v R X M} {q : Site → G →* U} {C : EdgeRule B}
variable {I : Type} [Fintype I] {net : Site → Region} {l : ℕ}
  {P : Readout B I net (2*n*N) (2*n) N l} {L : Setup S q b C N}

def colorsPeriod (n l a : ℕ) := 2*(l+2*n*a)+1
def cost (n l a : ℕ) := layers (l+2*n*a)

theorem control_radius (l s : ℕ) (p : 0 < a) : s ≤ l+s*a :=
  (Nat.le_mul_of_pos_right s p).trans (Nat.le_add_left ..)

def direction : Side → Bool
  | .top => false
  | .right => true

theorem bond_sep (pn : 0 < n) (N : ℕ) :
    SeparateCenters (2*n*N) (2*n) (fun i : Bond N ↦ gridPoint i.2) (fun i ↦ direction i.1) := by
  rintro ⟨u,i⟩ ⟨v,j⟩ ne e t
  have a : i = j := grid_injective (by positivity : 0 < 2*n) t
  subst j
  cases u <;> cases v <;> simp [direction] at e ne

omit [Group B] in
theorem SameAt.touch {x y : Density.Config B} (p : 0 < a)
    (hx : Density.Periodic N x) (hy : Density.Periodic N y) (d : Side) (i : Grid N)
    (h : SameAt a (gridPoint i) x y) :
    onGrid N x i = onGrid N y i ∧ onGrid N x (d.next i) = onGrid N y (d.next i) := by
  obtain ⟨z,t⟩ := d.next_eq i
  have m : d.axis ∈ box a := by cases d <;> simp [Side.axis,mem_box] <;> omega
  have q := h _ m
  rw [t,Texture.period_shift hx z,Texture.period_shift hy z] at q
  exact ⟨by simpa [onGrid] using h 0 (by simp [mem_box]),q⟩

namespace Setup

variable (L : Setup S q b C N) (read : Reader (balanced f.cell D B) P)
    (p : 0 < a) (color : colorsPeriod n l a ∣ 2*n*N)
include read p color

theorem first_schedule :
    Executes P (cost n l a) (fun j ↦ control s L.mesh.Y L.mesh.P (onGrid N (P.label j))) := by
  have y := L.mesh.positive
  let K := fun i : Grid N ↦ (tile n i).sup (enlarged f.cell D)
  have d (i j) (h : i ≠ j) : Disjoint (K i) (K j) :=
    Prod.disjoint_iff.mpr ((geo _ _).separated.on_sets (tiled_apart pn h))
  have sep : SeparateCenters (2*n*N) (2*n) gridPoint (fun _ : Grid N ↦ false) :=
    fun _ _ ne _ ↦ (grid_injective (by positivity : 0 < 2*n)).ne ne
  have sub (i) : K i ≤ (Onsiteability.window (2*n*N) (l+2*n*a) (shift (2*n) (gridPoint i))).sup
      (balanced f.cell D B) := by
    have z := (tile_window n i).trans (window_mono (control_radius l (2*n) p) _ _)
    exact (Finset.sup_mono z).trans (Finset.sup_mono_fun fun _ _ ↦ le_sup_left)
  refine read.schedule (by positivity) color sep d sub
    (fun i j ↦ pick s L.mesh.Y L.mesh.P (onGrid N (P.label j)) i)
    (fun i j ↦ L.mesh.choice_on _ i) ?_
  intro i j k e
  rw [pick,pick,(e.touch p (P.periodic j) (P.periodic k) .top i).1]

local instance : Fintype Side :=
  ⟨{.top,.right},fun i ↦ by cases i <;> simp⟩

theorem second_schedule (size : vertexSize b r j m ≤ n) :
    Executes P (cost n l a) (fun j ↦ L.secondGate (onGrid N (P.label j))) := by
  have y := L.mesh.positive
  let J := radius r j m
  let E := arena n b (edgeMargin b J) (N := N)
  let K := fun i ↦ (E i).sup (balanced f.cell D B)
  have d (i j) (h : i ≠ j) : Disjoint (K i) (K j) :=
    Prod.disjoint_iff.mpr ((balanced_geo _ _ _).separated.on_sets
      (arena_disjoint pn (Nat.le_add_right ..) (vertex_lengths size).2.1 h))
  have sub (i) : K i ≤ (Onsiteability.window (2*n*N) (l+2*n*a) (shift (2*n) (gridPoint i.2))).sup
      (balanced f.cell D B) :=
    Finset.sup_mono ((arena_window (vertex_lengths size).1 _ _).trans
      (window_mono (control_radius l _ p) _ _))
  have e : bonds N = Finset.univ := Finset.eq_univ_of_forall mem_bonds
  simp only [secondGate,second,e]
  refine read.schedule (by positivity) color (bond_sep pn N) d sub
    (fun i j ↦ value (select L.gates (onGrid N (P.label j)) i))
    (fun i j ↦ (L.open_gates _ _ _ _).2.1.local_value) ?_
  intro i j k t
  obtain ⟨u,v⟩ := t.touch p (P.periodic j) (P.periodic k) i.1 i.2
  rw [select,select,u,v]

end Setup
end Face
end Onsiteability
