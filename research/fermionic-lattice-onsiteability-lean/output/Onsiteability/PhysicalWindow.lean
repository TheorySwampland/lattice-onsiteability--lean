import Onsiteability.LocalTransport

/-!
# Uniform comparison of the physical input on a fixed four-face window

The bound may depend on the face size, which has already been fixed.
Only the old input is compared here. Its extra carrier is inert.
-/

noncomputable section
namespace Onsiteability
open Face Tangent Relabel

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}

def Face.Window (f : Family G) (D : ℕ) (B : Type) (n M : ℕ) (i : Grid N) (w : U) : Prop :=
  FullShift f.cell D B n i w ∧ ∀ g, Interlaces w (f.op (2*n*M) g) (f.op (2*n*N) g)
    ((box (4*n)).sup (enlarged f.cell D))

theorem Admissible.window [Finite G] (h : Admissible e f) (D : ℕ) (pn : 0 < n)
    (dvd : f.cell.q ∣ 2*n) :
    ∃ a : ℕ, ∀ M ≥ a, ∀ N ≥ a, ∀ (i : Grid N) (w : U),
      FullShift f.cell D B n i w → Face.Window f D B n M i w := by
  classical
  let _ := Fintype.ofFinite G
  choose t r ht using fun g ↦ h.patch g (4*n)
  obtain ⟨b,k,v⟩ := h
  let a := max 1 (max b (Finset.univ.sup t))
  have low (u : ℕ) (hu : a ≤ u) :
      Compatible f.cell.q b (2*n*u) ∧ ∀ g, Compatible f.cell.q (t g) (2*n*u) := by
    have pos : 0 < u := (le_max_left ..).trans hu
    have z := hu.trans (Nat.le_mul_of_pos_left u (by positivity : 0 < 2*n))
    obtain ⟨_,q⟩ := max_le_iff.mp z
    have y := max_le_iff.mp q
    have d := dvd_mul_of_dvd_left dvd u
    exact ⟨⟨by positivity,y.1,d⟩,fun g ↦
      ⟨by positivity,(Finset.le_sup (f := t) (Finset.mem_univ g)).trans y.2,d⟩⟩
  refine ⟨a,fun M hm N hn i w s ↦ ⟨s,fun g ↦ ?_⟩⟩
  obtain ⟨o,y⟩ := low M hm
  obtain ⟨p,z⟩ := low N hn
  have l := ((v _ o).1 g).2.local_value
  have r' := (v _ p).1 g
  have eq : Cut.AgreesOn (f.op (2*n*M) g) (f.op (2*n*N) g)
      ((box (4*n)).sup (enlarged f.cell D)) := by
    rw [enlarged,Finset.sup_sup]
    apply Cut.AgreesOn.sup
    · exact fun X hx ↦ PlaneValue.unique (ht g _ (y g) X hx).2 (ht g _ (z g) X hx).2
    · exact fun _ hx ↦ (l.fixes (Prod.disjoint_iff.mp (Carrier.sep D f.cell _ _)) hx).trans
        (r'.2.local_value.fixes (Prod.disjoint_iff.mp (Carrier.sep D f.cell _ _)) hx).symm
  have u := s.1
  rw [show shift (2*n) (gridPoint i) =
      shift f.cell.q (shift (2*n/f.cell.q) (gridPoint i)) by
    rw [← shift_mul,Nat.mul_div_cancel' dvd]] at u
  have cov : act w (f.op (2*n*N) g) = f.op (2*n*N) g :=
    u.covariant p.1 p.2.2 r'.2 r'.1
  intro X hx
  rw [eq X hx]
  exact Interlaces.of_act cov _ X hx

end Onsiteability
