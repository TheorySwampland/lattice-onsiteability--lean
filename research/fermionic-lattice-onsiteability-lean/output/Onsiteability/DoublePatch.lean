import Onsiteability.AutomaticSupport

/-! # Comparing physical neighborhoods on a separated net -/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {n : Site → Region} {S T A : Finset Site} {j k : ℕ} {u v : U}

theorem close_rev {x y : Site} (t : close j x y) : close j y x := by
  obtain ⟨a,b⟩ := t
  constructor <;> omega

theorem patch_base (s : S ⊆ A) (j : ℕ) : S ⊆ patch A S j :=
  fun x hx ↦ mem_patch.mpr ⟨s hx,x,hx,by simp [close]⟩

theorem patch_inside : patch A S j ⊆ A := Finset.filter_subset _ _

theorem patch_twice : patch A (patch A S j) k ⊆ patch A S (j+k) := by
  intro y hy
  obtain ⟨m,x,hx,t⟩ := mem_patch.mp hy
  obtain ⟨_,z,hz,l⟩ := mem_patch.mp hx
  exact mem_patch.mpr ⟨m,z,hz,close_add l t⟩

theorem patch_separate (h : ∀ x ∈ S, ∀ y ∈ T, ¬ close (j+k) x y) :
    Disjoint (patch A S j) (patch A T k) := by
  apply Finset.disjoint_left.mpr
  intro z hz hk
  obtain ⟨_,x,hx,tx⟩ := mem_patch.mp hz
  obtain ⟨_,y,hy,ty⟩ := mem_patch.mp hk
  exact h x hx y hy (close_add tx (close_rev ty))

theorem Separated.inf_sites (s : Separated n) :
    S.sup n ⊓ T.sup n ≤ (S ∩ T).sup n := by
  have e : S.sup n = (S ∩ T).sup n ⊔ (S \ T).sup n := by
    rw [← Finset.sup_union]
    congr 1
    ext x
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have d := Prod.disjoint_iff.mpr (s.on_sets
    (show Disjoint (S \ T) T from Finset.sdiff_disjoint))
  rw [e,inf_sup_right,disjoint_iff.mp d,sup_bot_eq]
  exact inf_le_left

theorem LocalEven.inter_sites (s : Separated n) (a : LocalEven (S.sup n) u)
    (b : LocalEven (T.sup n) u) : LocalEven ((S ∩ T).sup n) u :=
  (a.inf b).mono s.inf_sites

theorem Bidirectional.transport (p : Bidirectional n A j u) (g : Geometric n)
    (s : S ⊆ A) (hv : LocalEven (S.sup n) v) : LocalEven ((patch A S j).sup n) (Onsiteability.act u v) :=
  ⟨p.forward.patch g p.localEven s _ hv.1,
    (Cut.preserves_even p.localEven.2 _).trans (congrArg (conjugate u) hv.2)⟩

theorem Bidirectional.on_patch (p : Bidirectional n A j u) (g : Geometric n)
    (hv : LocalEven ((patch A S k).sup n) v) :
    LocalEven ((patch A S (k+j)).sup n) (Onsiteability.act u v) :=
  (p.transport g patch_inside hv).mono (Finset.sup_mono patch_twice)

namespace CircleNet
variable {s : CircleNet} {a b c d : ℝ}

theorem overlapping (s : CircleNet) (ac : a ≤ c) (cb : c ≤ b) (da : d ≤ a+s.period) :
    s.slice a b ∩ s.slice c d ⊆ s.slice c b := by
  intro x hx
  obtain ⟨m,n⟩ := Finset.mem_inter.mp hx
  rw [← s.slice_split ac cb,Finset.mem_union] at m
  exact m.resolve_left (Finset.disjoint_right.mp (s.slice_disjoint le_rfl da) n)

theorem Step.not_close {ε : ℝ} (h : s.Step 0 j ε)
    (bc : b+ε ≤ c) (da : d+ε ≤ a+s.period)
    (x : Site) (hx : x ∈ s.slice a b) (y : Site) (hy : y ∈ s.slice c d) :
    ¬ close j x y := by
  intro m
  have k := h.moved le_rfl hx (s.slice_sub _ _ hy) m
  exact Finset.disjoint_left.mp (s.slice_disjoint bc (by linarith)) k hy

end CircleNet
end Onsiteability
