import Onsiteability.GradedPlacement

/-! # Angular positions of the three half-plane masks with column zero on the east -/

noncomputable section
namespace Onsiteability.Face
open Density Density.Texture Plaquette
open Onsiteability.Texture (Square Edge Edges rep reduce)
open scoped Classical
variable {B : Type} [Group B] [Fintype B]
  {N n d D b r j m a : ℕ} [NeZero N] [NeZero d] {c : Cell}
  {net aux : Site → Region} {K : Square N → Region} {f : Square N → Address}
  {P : Resolution ((torus (2*n*(d*N))).sup aux) (torus (2*n*(d*N)) → B)}
variable {p : PhysicalPanel P K net a f} {u t : B → Bits B} {c₀ : B → B → Bits B}
  {v : 0 < 2*n*(d*N)} {l : ℕ} {M : Mask}
variable {Z : B → U} {U₀ : B → U} {e₀ : B → Bits B}
variable {D₀ : Disk} {q τ ζ ρ k : ℕ} {A S : Finset Site} {V : U} {g : B}
  {y : Square N → Site}
open Cut
variable {A₀ : Arc} {d₀ : Cut} {b₀ : ℝ} {β i : ℕ} {U₁ : B → U}
open Plaquette.Round
variable {w : ℕ}

omit [NeZero d] in
theorem Wired.placement (wire : Wired p) (hp : 0 < 2*n*d)
    (same : d₀.inside = D₀.sites 0) (e : D₀ = disk (2*n*d) l w)
    (large : D₀.Large m) (fit : FitsDisk D₀ (2*n*(d*N)) ρ)
    (s : 2*n*d + gradeWidth n a d + ζ ≤ w) (size : wide w ≤ β) (bw : wide w ≤ m)
    (c : Cell) :
    WordPlacement p D₀ d₀ (eastArc D₀) (quarter D₀) l ζ β m := by
  subst D₀
  intro z r hr ne
  have q := forward_cross hp hr ne
  have inside := forward_belt s size q
  rw [wire.supp_eq,plane_window (inside.trans ((rim_subset ..).trans fit.subset))]
  have b : gradeWidth n a d ≤ w := by omega
  have d' : (2*n*d:ℕ) ≤ w := by omega
  have v₀ := q.trans (by exact_mod_cast Nat.mul_le_mul_left 2 d' :
    2*((2*n*d:ℕ):ℝ) ≤ 2*w)
  let E := disk (2*n*d) l w
  have place {G : Arc} (t : Marked E G (shift (2*n*d) (coord z.2))) :=
    (marked_sector b (large.lower bw) same t v₀).trans (Cut.sector_grow c large bw)
  refine ⟨inside,fun h ↦ place ?_,fun h ↦ place ?_,fun h ↦ place ?_⟩
  · simp [backHalf,Plaquette.east] at h
    exact other_site Round.center (large.lower bw) h.le (in_thin v₀)
  · simp only [bottom,Plaquette.east,Bool.and_eq_true,decide_eq_true_eq] at h
    exact first_site Round.center large.radius_pos.le h.1 h.2 _
  · simp only [top,Plaquette.east,Bool.and_eq_true,decide_eq_true_eq] at h
    exact last_site Round.center large.radius_pos.le h.1 h.2.le _

end Onsiteability.Face
