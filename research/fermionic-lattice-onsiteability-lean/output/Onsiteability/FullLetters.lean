import Onsiteability.JointLabel

/-!
# A full readout on the real enlarged torus

Only the quotient label at the origin of each face is read. The
remaining bosons carry the same honest site action and can be ignored.
-/

noncomputable section
namespace Onsiteability.Face
open Density Texture

variable {G B I : Type} [Group G] [Group B] [Fintype B] [Fintype I]
  {e : Extension G B} {L : ℕ}

namespace Letters
variable {n N : ℕ} (p : Letters e (2*n*N) I)

def field (i : I) (z : Point) := p.read i (wrap (2*n*N) (shift (2*n) z))

theorem field_periodic (i : I) : Periodic N (p.field i) := by
  have q (z : Site) : translate (N • z) (p.field i) = p.field i := by
    have h : N • z = shift N z := by ext <;> simp [shift]
    funext x
    rw [translate,h,add_comm,field,shift_add,← shift_mul,wrap_add_period]
    rfl
  exact ⟨q ex,q ey⟩

def readout (p : Letters e (2*n*N) I) (pn : 0 < n) (pN : 0 < N) (c : Cell) (D : ℕ) :
    Readout B I (recorded c D B) (2*n*N) (2*n) N 0 where
  toResolution := p.joint.promote (Finset.sup_mono_fun fun _ _ ↦ le_sup_right)
  label := p.field
  periodic := p.field_periodic
  test z i j h := by
    have b := wrap_mem (by positivity : 0 < 2*n*N) (shift (2*n) z)
    obtain ⟨Z,hZ,t⟩ := p.distinguish i j b h
    have y : wrap (2*n*N) (shift (2*n) z) ∈ window (2*n*N) 0 (shift (2*n) z) :=
      Finset.mem_image.mpr ⟨0,by simp [mem_box],by rw [add_zero]⟩
    have m := Finset.le_sup (f := recorded c D B) y
    exact ⟨Z,localAlg_mono (le_trans (show _ ≤ recorded c D B _ from le_sup_right) m) hZ,t⟩

variable (pn : 0 < n) (pN : 0 < N) (c : Cell) (D : ℕ)

theorem reader : Reader (balanced c D B) (p.readout pn pN c D) := by
  refine ⟨fun _ _ ↦ le_sup_left,fun i u l ↦ ?_⟩
  exact commute_external (Prod.disjoint_iff.mp (register_sep c D B _ _)) l.1 l.2 (p.joint.mem i)

theorem complete (s : Section e) : (p.readout pn pN c D).Full := by
  let _ : NeZero N := ⟨Nat.ne_of_gt pN⟩
  intro x h
  let w := fun j : Square N ↦ wrap (2*n*N) (shift (2*n) (rep j))
  have l : Function.Injective w := anchor_injective (by positivity)
  have f (y : Site) : ∃ b : B, ∀ i, w i = y → b = x (rep i) := by
    by_cases a : ∃ i, w i = y
    · obtain ⟨i,rfl⟩ := a
      exact ⟨x (rep i),fun j e ↦ by rw [l e]⟩
    exact ⟨1,fun i t ↦ (a ⟨i,t⟩).elim⟩
  choose b hb using f
  obtain ⟨j,u,v⟩ := p.full s b
  refine ⟨j,funext fun z ↦ ?_,v⟩
  have t (i : Square N) : p.field j (rep i) = x (rep i) :=
    (u (w i) (wrap_mem (by positivity) _)).trans (hb _ i rfl)
  exact (Interaction.field_at (p.field_periodic j) z).symm.trans
    ((t _).trans (Interaction.field_at h z))

theorem permutes (g : G) (i : I) :
    let r := p.readout pn pN c D
    ∃ j, r.label j = e.rightHom g • r.label i ∧
      r.P j * ((p.action g).val * r.P i) = (p.action g).val * r.P i := by
  obtain ⟨j,t,u⟩ := p.shift_label i g
  exact ⟨j,funext fun z ↦ t _ (wrap_mem (by positivity) (shift (2*n) z)),u⟩

end Letters
end Onsiteability.Face
