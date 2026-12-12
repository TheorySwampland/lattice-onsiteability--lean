import Onsiteability.BandLayout

/-! # Simultaneous first layer at disjoint block boundaries -/

noncomputable section
namespace Onsiteability.Cut

variable {u : U} {S : Region} {n : Site → Region} {arena : Set Site} {L r : ℕ}
  {ds : List BandLayout}

def Avoids (ds : List BandLayout) (R : Region) := ∀ d ∈ ds, Disjoint d.full R

def Spaced (ds : List BandLayout) := ds.Pairwise fun a b ↦ Disjoint a.carrier b.carrier

theorem first_layer (hu : u.val ∈ localAlg S) (hn : Separated n) (hd : Spaced ds)
    (hs : ∀ d ∈ ds, d.Valid u S n arena L r) :
    ∃ l : Layer, ValidLayer n arena L r l ∧
      (∀ g ∈ l, ∃ d ∈ ds, g.support = d.carrier) ∧
      (∀ d ∈ ds, d.Aligned u (layerValue l)) ∧
      ∀ M, Avoids ds M → ∀ X ∈ localAlg M, conjugate (layerValue l) X = X := by
  induction ds with
  | nil =>
    refine ⟨[],by simp [ValidLayer],by simp,by simp,fun _ _ X _ ↦ ?_⟩
    exact conjugate_one X
  | cons d ds ih =>
    have m := hs d List.mem_cons_self
    have k := List.pairwise_cons.mp hd
    have sub : ∀ c ∈ ds, c.Valid u S n arena L r :=
      fun c hc ↦ hs c (List.mem_cons_of_mem _ hc)
    obtain ⟨l,hl,loc,al,fl⟩ := ih k.2 sub
    obtain ⟨w,mw,aw,gw⟩ := m.choose hu
    let g : Gate := ⟨d.carrier,w⟩
    have sep : ∀ c ∈ ds, Disjoint d.full c.full := fun c hc ↦
      (Prod.disjoint_iff.mpr (hn.on_sets (k.1 c hc))).mono m.placed (sub c hc).placed
    refine ⟨g::l,⟨List.pairwise_cons.mpr ⟨fun b hb ↦ ?_,hl.1⟩,fun b hb ↦ ?_⟩,
      fun b hb ↦ ?_,fun c hc ↦ ?_,fun M hm X hx ↦ ?_⟩
    · obtain ⟨c,hc,e⟩ := loc b hb
      rw [e]
      exact k.1 c hc
    · rcases List.mem_cons.mp hb with rfl|hb
      · exact gw
      · exact hl.2 b hb
    · rcases List.mem_cons.mp hb with rfl|hb
      · exact ⟨d,List.mem_cons_self,rfl⟩
      · obtain ⟨c,hc,e⟩ := loc b hb
        exact ⟨c,List.mem_cons_of_mem _ hc,e⟩
    · change c.Aligned u (w * layerValue l)
      rcases List.mem_cons.mp hc with rfl|hc
      · exact aw.before (fl _ fun a ha ↦ (sep a ha).symm)
      · exact (al c hc).after (sub c hc)
          (fun _ hx ↦ mw.fixes (Prod.disjoint_iff.mp (sep c hc)) hx)
    · change conjugate (w * layerValue l) X = X
      rw [conjugate_mul,fl M (fun c hc ↦ hm c (List.mem_cons_of_mem _ hc)) X hx]
      exact mw.fixes (Prod.disjoint_iff.mp (hm d List.mem_cons_self)) hx

end Onsiteability.Cut
