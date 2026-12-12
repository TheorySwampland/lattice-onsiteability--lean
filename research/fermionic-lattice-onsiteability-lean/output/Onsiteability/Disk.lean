import Onsiteability.Circuit
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Disks, collars, cuts and intervals

Atlas 96, "Exact lattice action" and "One compatible vanishing condition".
A disk is sampled at integer sites. Arc coordinates are measured in length units,
modulo the circumference, so a fixed end buffer is independent of the radius.
The large numerical margins merely separate the two ends and the complementary arc.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

/-- Complex coordinate of an integer site. -/
def position (x : Site) : ℂ := (x.1 : ℂ) + (x.2 : ℂ) * Complex.I

/-- A geometric disk with an arbitrary center. Only large positive radii are used. -/
structure Disk where
  /-- The center in the physical plane. -/
  center : ℂ
  /-- Radius in lattice units. -/
  radius : ℝ

/-- Geometric interval data in the oriented boundary coordinate. -/
structure Arc where
  /-- Left endpoint, taken modulo the circumference. -/
  start : ℝ
  /-- Positively oriented length. -/
  length : ℝ

/-- Separation larger than the light cone of a depth- and range-`r` circuit. -/
def buffer (r : ℕ) : ℝ := 100 * (r + 1 : ℝ) ^ 2

namespace Disk
variable (D : Disk)

/-- Physical sites in a disk with a specified signed radial padding. -/
def sites (t : ℝ) : Finset Site :=
  let a := D.radius + t
  (Finset.Icc (⌊D.center.re - a⌋ : ℤ) ⌈D.center.re + a⌉ ×ˢ
    Finset.Icc (⌊D.center.im - a⌋ : ℤ) ⌈D.center.im + a⌉).filter
      (fun x ↦ ‖position x - D.center‖ ≤ a)

/-- Interior away from the cutoff. -/
def core (r : ℕ) : Finset Site := D.sites (-(r : ℝ))

/-- Outer extent of the cutoff. -/
def outer (r : ℕ) : Finset Site := D.sites r

/-- The annulus where the choice of cutoff can matter. -/
def collar (r : ℕ) : Finset Site := D.outer r \ D.core r

/-- Circumference for the arclength parameter. -/
def circumference : ℝ := 2 * Real.pi * D.radius

/-- A half-open arc in the collar. Adjacent cuts allocate every site to just one side. -/
def band (r : ℕ) (s len : ℝ) : Finset Site :=
  (D.collar r).filter fun x ↦ ∃ k : ℤ,
    let y := D.radius * (position x - D.center).arg + (k : ℝ) * D.circumference
    s ≤ y ∧ y < s + len

/-- A bounded endpoint neighborhood. -/
def cap (r : ℕ) (t : ℝ) : Finset Site := D.band r (t - r) (2 * (r : ℝ))

/-- An interval thickened at both ends by a fixed amount. -/
def thick (r : ℕ) (s len : ℝ) : Finset Site :=
  D.band r (s - r) (len + 2 * (r : ℝ))

/-- A size condition ensuring distinct, well-separated cuts. -/
def Large (r : ℕ) : Prop := 20 * buffer r ≤ D.radius

/-- Both the interval and the omitted arc have macroscopic length relative to the buffer. -/
def Long (r : ℕ) (I : Arc) : Prop :=
  4 * buffer r ≤ I.length ∧ I.length + 4 * buffer r ≤ D.circumference

theorem band_subset (r : ℕ) (s len : ℝ) : D.band r s len ⊆ D.collar r :=
  Finset.filter_subset _ _

theorem collar_disjoint (r : ℕ) : Disjoint (D.core r) (D.collar r) := by
  exact Finset.disjoint_left.mpr fun _ hx hy ↦ (Finset.mem_sdiff.mp hy).2 hx

end Disk
end Onsiteability
