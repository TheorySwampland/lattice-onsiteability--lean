import Onsiteability.LinkedActions

/-!
# Transport the two conjugations of the first face control

Information outside the four specified faces is left arbitrary.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent
open scoped Classical

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {s : Section e}
  {f : Family G} {M N D j r k m n b a : ℕ} {pn : 0 < n}
  {v R : Site → G →* U} {X : G → U}

def SeesFour (n a : ℕ) (i : Grid M) (x : Site) : Prop :=
  ∀ l : Grid M, ∀ y ∈ tile n l, Near (2*n*M) a x y → touches i l

namespace Mesh
variable (S : Mesh s f D j r k m pn v R X M) (T : Mesh s f D j r k m pn v R X N)
variable {w : U} {l : Grid M} {i o : Grid N} {x : Site}
  (h : Window f D B n M i w) (q : Links S.large i l o)
variable {z : Grid M → B} {y : Grid N → B}

theorem choice_on (z : Grid M → B) :
    OnTiles (enlarged f.cell D) n (pick s S.Y S.P z) :=
  S.data.pick_local s (fun i ↦ (S.ref_tile i).1) z

theorem control_into (z : Grid M → B) (l : Grid M) :
    Carries (control s S.Y S.P z)⁻¹ ((tile n l).sup (enlarged f.cell D))
      ((tile n l).sup (enlarged f.cell D)) := by
  have g := (geo f.cell D).separated
  have k := S.choice_on z
  intro X hx
  rw [control,← k.across_inv g pn,k.inv.at_tile g pn l X hx]
  exact (k l).inv.ad_mem hx

include h

include q in
theorem link_control (a : z l = y o) :
    Interlaces w (control s S.Y S.P z) (control s T.Y T.P y) ((tile n l).sup (enlarged f.cell D)) ∧
    Interlaces w (control s S.Y S.P z)⁻¹ (control s T.Y T.P y)⁻¹ ((tile n l).sup (enlarged f.cell D)) := by
  let R := (tile n l).sup (enlarged f.cell D)
  have g := (geo f.cell D).separated
  have b (u) : Carries (S.P l u)⁻¹ R R := fun _ hx ↦ ((S.ref_tile l).1.1 u).inv.ad_mem hx
  have k : Interlaces w (pick s S.Y S.P z l) (pick s T.Y T.P y o) R := by
    rw [pick,pick,a]
    exact (Interlaces.of_act (S.align_copy T h q _) R).compose
      ((S.link_p T h q _).inv (b _)) (b _)
  have c := k.replace ((S.choice_on z).at_tile g pn l) ((T.choice_on y).at_tile g pn o)
    (S.linked_tile T h q)
  exact ⟨c,c.inv (S.control_into z l)⟩

theorem linked_initial (hx : x ∈ torus (2*n*M)) (fov : SeesFour n (m+j) S.start x)
    (a : around S.start z = around i y) (g : B) :
    Interlaces w (S.Z g z) (T.Z g y) (enlarged f.cell D x) := by
  let R := enlarged f.cell D
  let L := 2*n*M
  let F := fun r ↦ (torus L).filter (Near L r x)
  let v := lift s g
  have lookup {r} (hr : r ≤ m+j) {u} (hu : u ∈ F r) :
      ∃ l o, u ∈ tile n l ∧ Links S.large i l o := by
    obtain ⟨b,t⟩ := Finset.mem_filter.mp hu
    obtain ⟨l,z,hz,rfl⟩ := tile_cases pn S.positive b
    have c : placeAt n l z ∈ tile n l := Finset.mem_image_of_mem _ hz
    obtain ⟨o,q⟩ := links_from i (fov l _ c (t.widen hr))
    exact ⟨l,o,c,q⟩
  obtain ⟨l,o,b,t⟩ := lookup le_rfl (Finset.mem_filter.mpr ⟨hx,Near.refl _ _ x⟩)
  have k := (S.ref_all v).2.inv.zero_at (Finset.Subset.refl _) hx
  have h₀ := ((S.link_t T h t v).mono (Finset.le_sup b)).inv k
  have e : (g⁻¹ • z) l = (g⁻¹ • y) o := congrArg (fun j ↦ g⁻¹*j) (t.label a)
  have h₁ := (S.link_control T h t e).1.mono (Finset.le_sup b)
  have h₂ : Interlaces w (S.A v) (T.A v) ((F j).sup R) := by
    refine Interlaces.aggregate fun u hu ↦ ?_
    obtain ⟨l,o,b,t⟩ := lookup (Nat.le_add_left j m) hu
    exact S.link_input T h t b v
  have h₃ : Interlaces w (control s S.Y S.P z)⁻¹ (control s T.Y T.P y)⁻¹ ((F (m+j)).sup R) := by
    refine Interlaces.aggregate fun u hu ↦ ?_
    obtain ⟨l,o,b,t⟩ := lookup le_rfl hu
    exact (S.link_control T h t (t.label a)).2.mono (Finset.le_sup b)
  have u := S.first (g⁻¹ • z)
  have b' := (h₂.compose h₁ (u.forward x hx))
  have c := h₃.compose b' (((S.input v).2.mul u).forward x hx)
  simp only [Z,initial,output,residue,proj_lift,smul_inv_smul,mul_assoc _ (S.A (lift s g)) (control _ _ _ _),
    mul_assoc _ (T.A (lift s g)) (control _ _ _ _)]
  exact c.compose h₀ k

end Mesh
end Onsiteability.Face
