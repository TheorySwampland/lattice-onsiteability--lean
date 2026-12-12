import Onsiteability.NeutralArc

/-! # Enlarging the three implementations while preserving their exact values -/

noncomputable section
namespace Onsiteability
open Cut
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {R : Region} {p : Resolution R I}
  {K : J → Region} {D : Disk} {A : Arc} {d : Cut} {s : CircleNet} {n : Site → Region}
  {L r m j k : ℕ} {a b t e w : ℝ} {u v z : U}
variable {S T : Finset Site} {X Y : Set Site}

namespace Implemented

theorem widen (h : Implemented n X L j u) (t : j ≤ k) : Implemented n X L k u := by
  obtain ⟨C,c,e⟩ := h
  exact ⟨C,c.widen t,e⟩

theorem enlarge (h : Implemented n X L j u) (t : X ⊆ Y) : Implemented n Y L j u := by
  obtain ⟨C,c,e⟩ := h
  exact ⟨C,c.enlarge t,e⟩

theorem on_set (h : Implemented n S L j u) (t : S ⊆ T) : Implemented n T L j u :=
  h.enlarge (Finset.coe_subset.mpr t)

theorem mul (h : Implemented n S L j u) (y : Implemented n S L k v) :
    Implemented n S L (j+k) (u*v) := by
  obtain ⟨C,c,rfl⟩ := h
  obtain ⟨H,t,rfl⟩ := y
  exact ⟨_,c.chain t,value_append ..⟩

theorem localEven (h : Implemented n S L j u) : LocalEven (S.sup n) u := by
  obtain ⟨C,c,rfl⟩ := h
  exact c.local_value

theorem mobile (h : Implemented n S L j u) (t : S ⊆ T) (s : Separated n) :
    Mobile n T L (j*j) u := by
  obtain ⟨C,c,rfl⟩ := h.on_set t
  exact c.mobile s

theorem unroll (h : Implemented n S L j u) (sub : S ⊆ D.sites 0)
    (fit : FitsDisk D L k) (t : j ≤ k) : Implemented n S 0 j u := by
  obtain ⟨C,c,rfl⟩ := h
  obtain ⟨a,b,m⟩ := fit
  exact ⟨C,c.unroll (sub.trans b) (by omega),rfl⟩

theorem recode {m : Site → Region} (h : Implemented n S L j u)
    (e : IsEven v.val) (t : ∀ i ∈ S, Carries v (n i) (m i)) :
    Implemented m S L j (act v u) := by
  obtain ⟨C,c,rfl⟩ := h
  exact ⟨_,c.change_slots e t,recode_value ..⟩

theorem shift_sector (h : Implemented n (d.sector D m A) 0 j u)
    (z : Implemented n d.inside 0 k v) (c : Cell) (s : Separated n)
    (hd : D.Large r) (b : m+8*(k*k) ≤ r) :
    Implemented n (d.sector D r A) 0 (k+j+k) (act v⁻¹ u) := by
  obtain ⟨C,w,rfl⟩ := z
  exact h.restrict_change s w Finset.inter_subset_left (Cut.patch_sector c hd b) (fun _ _ ↦ le_rfl)

end Implemented

theorem NeutralOn.unroll (h : NeutralOn p K n S L j u) (sub : S ⊆ D.sites 0)
    (fit : FitsDisk D L k) (t : j ≤ k) : NeutralOn p K n S 0 j u := by
  obtain ⟨C,c,a,rfl⟩ := h
  obtain ⟨x,b,m⟩ := fit
  exact ⟨C,c.unroll (sub.trans b) (by omega),a,rfl⟩

theorem Cut.sector_grow (c : Cell) (hd : D.Large r) (t : m ≤ r) :
    d.sector D m A ⊆ d.sector D r A :=
  (patch_base (show d.sector D m A ⊆ d.inside from Finset.inter_subset_left) 0).trans
    (Cut.patch_sector c hd (by omega))

end Onsiteability
