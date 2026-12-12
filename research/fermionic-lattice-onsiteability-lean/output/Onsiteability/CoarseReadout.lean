import Onsiteability.CoarseField

/-! # A simultaneous local readout at the coarse scale -/

noncomputable section
namespace Onsiteability.Face
open Density Texture

abbrev PairAlphabet (d : ℕ) (B : Type) := (Grid d → B) × B

variable {G B I J : Type} [Group G] [Group B] [Fintype B] [Fintype I] [Fintype J]
  {e : Extension G B} {s : Section e} {n N d D : ℕ} [NeZero N] {c : Cell} {Q : G →* U}
  (p : Letters e (2*n*(d*N)) I) (y : SlotReadout s (2*n*(d*N)) Q J)

def dualField (i : I × J) : Config (PairAlphabet d B) :=
  fun z ↦ (coarse d (p.field i.1) z,y.read i.2 (blockSite n d (reduce N z)))

omit [NeZero N] in
theorem dual_periodic (i : I × J) : Periodic N (dualField p y i) :=
  Pack.pair_periodic (coarse_periodic (p.field_periodic i.1)) (fun j ↦ y.read i.2 (blockSite n d j))

def dual (c : Cell) (D : ℕ) (pn : 0 < n) (pd : 0 < d) :
    Readout (PairAlphabet d B) (I × J) (recorded c D B) (2*n*(d*N)) (2*n*d) N (2*n*d) where
  toResolution := dualRead p y c D
  label := dualField p y
  periodic := dual_periodic p y
  test z i j h := by
    have := NeZero.pos N
    have ht := window_subset (by positivity : 0 < 2*n*(d*N)) (2*n*d) (shift (2*n*d) z)
    by_cases u : coarse d (p.field i.1) z = coarse d (p.field j.1) z
    · have t : y.read i.2 (blockSite n d (reduce N z)) ≠ y.read j.2 (blockSite n d (reduce N z)) :=
        fun k ↦ h (Prod.ext u k)
      exact dualRead_test p y c D (x := 0) i j ht (Or.inr ⟨slot_window n d N pd z,t⟩)
    obtain ⟨l,m⟩ := Function.ne_iff.mp u
    exact dualRead_test p y c D (z := 0) i j ht (Or.inl ⟨origin_window n d N z l,m⟩)

theorem block_site_mem (pn : 0 < n) (pd : 0 < d) (i : Square N) :
    blockSite n d i ∈ torus (2*n*(d*N)) := by
  rw [← Nat.mul_assoc (2*n) d N]
  exact wrap_mem (Nat.mul_pos (by positivity) (NeZero.pos N)) _

theorem dual_shift {i j : I × J} {g : G} (pn : 0 < n) (pd : 0 < d)
    (h : p.field j.1 = e.rightHom g • p.field i.1)
    (k : ∀ x ∈ torus (2*n*(d*N)), y.read j.2 x = e.rightHom g * y.read i.2 x) :
    dualField p y j = e.rightHom g • dualField p y i := by
  funext z
  refine Prod.ext ?_ (k _ (block_site_mem pn pd _))
  change coarse d (p.field j.1) z = _
  rw [h]
  rfl

theorem mode_recorded (c : Cell) (D : ℕ) (B : Type) (pd : 0 < d) :
    Placed (recorded c D B) (2*n*d) (2*n*d) (blockMode n d (N := N)) := by
  intro i
  have m : n ≤ 2*n*d := (show n ≤ 2*n by omega).trans (Nat.le_mul_of_pos_right _ pd)
  have a := (Finset.sup_mono (f := balanced c D B)
    (window_mono m (2*n*d*N) (shift (2*n*d) (rep i)))).trans
      (Finset.sup_mono_fun (g := recorded c D B) fun _ _ ↦ le_sup_left)
  exact a.1 (mode_placed c D n d N B i)

end Onsiteability.Face
