import Onsiteability.SpectatorCopy

/-! # Localize an ambient conjugation to a doubled strip -/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {L j : ℕ} {t : Site → Region} {A H : Finset Site} {u v : U}

theorem Parallel.stationary (g : Separated t) (a : H ⊆ A) {w : Site → U}
    (l : ∀ i ∈ H, LocalEven (t i) (w i)) : Mobile t A L 0 (over H w) := by
  have b {p : Site → U} (h : ∀ i ∈ H, LocalEven (t i) (p i)) (i : Site) (_ : i ∈ A) :
      Carries (over H p) (t i) (t i) := by
    by_cases m : i ∈ H
    · intro X hx
      rw [on_one (fun _ _ _ _ e ↦ g _ _ e) h m X hx]
      exact (h _ m).ad_mem hx
    have d : Disjoint (H.sup t) (t i) :=
      Finset.disjoint_sup_left.mpr fun k hk ↦ g k i fun e ↦ m (e ▸ hk)
    exact Carries.fixed fun _ hx ↦ (local_over h).fixes (Prod.disjoint_iff.mp d) hx
  refine Mobile.of_stationary ((local_over l).mono (Finset.sup_mono a)) (b l) ?_
  rw [← inv (fun _ _ _ _ e ↦ g _ _ e) l]
  exact b (p := fun i ↦ (w i)⁻¹) (fun i hi ↦ (l i hi).inv)

namespace Relabel

theorem copy_set (g : Geometric t) (a : H ⊆ torus L) :
    ∃ w, LocalEven (H.sup (doubled t L)) w ∧ Mobile (doubled t L) (torus L) L 0 w ∧
      Carries w (H.sup t) (H.sup (twin t L)) := by
  choose! p l b using fun i (hi : i ∈ H) ↦ copy_site g (a hi)
  have d := doubled_sep t L
  refine ⟨_,Parallel.local_over l,Parallel.stationary d a l,Carries.aggregate fun i hi X hx ↦ ?_⟩
  have m := localAlg_mono (doubled_le g (a hi)) hx
  rw [Parallel.on_one (fun _ _ _ _ e ↦ d _ _ e) l hi _ m]
  exact b i hi X hx

theorem copy_commute (g : Geometric t) (a : H ⊆ torus L) (l : LocalEven ((torus L).sup t) v)
    (s : LocalEven (H.sup t) u) {w : U} (b : Carries w (H.sup t) (H.sup (twin t L))) :
    Commute v (act w u) := by
  have d : Disjoint ((torus L).sup t) (H.sup (twin t L)) :=
    Finset.disjoint_sup_left.mpr fun _ hx ↦ Finset.disjoint_sup_right.mpr fun _ hy ↦ twin_fresh g hx (a hy)
  exact Subtype.ext (commute_external (Prod.disjoint_iff.mp d) l.1 l.2 (b _ s.1)).eq

theorem localized_identity {w : U} (h : Commute v (act w u)) :
    act (act v w⁻¹ * w) u = act v u := by
  rw [← act_act,show act v w⁻¹ = v*w⁻¹*v⁻¹ from rfl,← act_act,← act_act]
  have z : act v⁻¹ (act w u) = act w u := by
    rw [act,h.inv_left.eq,mul_inv_cancel_right]
  rw [z,act_act w⁻¹ w,inv_mul_cancel,one_act]

end Relabel

namespace Face
open Relabel

theorem localized_swap {n N k : ℕ} (pn : 0 < n) (p : 0 < N) (g : Geometric t)
    (h : Mobile t (torus (2*n*N)) (2*n*N) j v) :
    let m := doubled t (2*n*N)
    ∃ w, LocalEven ((strip n N (k+j)).sup m) w ∧
      Mobile m (torus (2*n*N)) (2*n*N) (j+j) w ∧
      ∀ u, LocalEven ((strip n N k).sup t) u → act w u = act v u := by
  let m := doubled t (2*n*N)
  have d := doubled_sep t (2*n*N)
  have b := strip_sub pn p k
  obtain ⟨w,l,q,c⟩ := copy_set g b
  have h' := h.extend d (fun _ hi ↦ doubled_le g hi)
  have z := spread_strip pn p d h' l.inv
  have y := l.mono (Finset.sup_mono (strip_mono (Nat.le_add_right k j)))
  exact ⟨act v w⁻¹ * w,z.mul y,((h'.mul q.inv).mul h'.inv).mul q,
    fun _ s ↦ localized_identity (copy_commute g b h.localEven s c)⟩

end Face
end Onsiteability
