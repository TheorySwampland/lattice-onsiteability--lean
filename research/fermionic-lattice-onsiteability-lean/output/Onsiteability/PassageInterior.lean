import Onsiteability.PassageTarget

/-!
# A region for simultaneous comparison of the full and interval actions

The radial and the angular bounds play different roles. Close to the
division point this region contains the full overlap of both pairs of
half products, even when they leave the original belt.
-/

noncomputable section
namespace Onsiteability.Passage
open scoped Classical
variable (p : Passage) {j k : ℕ}

def deep (j : ℕ) := p.sites (120+j) (p.a+140*p.w) (p.b-140*p.w)
def inside (j : ℕ) := (p.deep j).sup p.n

theorem deep_sub (j : ℕ) : p.deep j ⊆ p.d.inside := p.sub _ _ _

theorem deep_mono (h : j ≤ k) : p.deep j ⊆ p.deep k :=
  p.sites_mono (Nat.add_le_add_left h _) le_rfl le_rfl

theorem joint_deep : p.sites 100 p.mid p.mid ⊆ p.deep 0 :=
  p.sites_mono (by decide : 100 ≤ 120+0) (by linarith [p.room.1,p.pos])
    (by linarith [p.room.2.1,p.pos])

theorem covered :
    p.sites 12 p.a p.b ⊆ (p.sites 30 p.a p.a ∪ p.sites 30 p.b p.b) ∪ p.deep 0 := by
  have g : 30 ≤ 1000 := by decide
  let s := p.d.circle p.c (p.large.lower (p.radius_le g))
  intro x hx
  obtain ⟨m,i,h,e⟩ := s.mem.mp (p.to_slice g (by decide : 12 ≤ 30) p.a p.b hx)
  have f := p.pos
  push_cast at h e
  by_cases l : s.lift x i < p.a+30*p.w
  · apply Finset.mem_union_left
    apply Finset.mem_union_left
    rw [← p.as_slice g]
    exact s.mem.mpr ⟨m,i,by push_cast; linarith,by push_cast; linarith⟩
  by_cases r : p.b-30*p.w ≤ s.lift x i
  · apply Finset.mem_union_left
    apply Finset.mem_union_right
    rw [← p.as_slice g]
    exact s.mem.mpr ⟨m,i,by push_cast; linarith,by push_cast; linarith⟩
  apply Finset.mem_union_right
  have v : 120+0 ≤ 1000 := by decide
  let c := p.a+140*p.w-↑(120+0:ℕ)*p.w
  let d := p.b-140*p.w+↑(120+0:ℕ)*p.w
  have v' : x ∈ s.slice c d := s.mem.mpr ⟨m,i,by unfold c; push_cast; linarith,
    by unfold d; push_cast; linarith⟩
  have u : p.radius 30 ≤ p.radius (120+0) :=
    Nat.mul_le_mul_right _ (by decide : 30 ≤ 120+0)
  rw [deep,← p.as_slice v]
  change x ∈ (p.d.circle p.c (p.large.lower (p.radius_le v))).slice c d
  rw [show d = c+(d-c) by ring,p.d.circle_strip]
  unfold s at v'
  rw [show d = c+(d-c) by ring,p.d.circle_strip] at v'
  exact p.d.strip_widen p.D u _ _ v'

theorem deep_belt {x : Site} (hj : j ≤ 10) (a : x ∈ p.deep j)
    (b : x ∈ p.d.belt p.D p.r) :
    x ∈ p.original.slice (p.a+10*p.w) (p.b-10*p.w) := by
  have t := p.on_belt (p.deep_mono hj a) b
  exact p.original.slice_mono (by push_cast; linarith) (by push_cast; linarith) t

theorem deep_strip {x : Site} (hj : j ≤ 10) (a : x ∈ p.deep j)
    (b : x ∈ p.d.belt p.D p.r) : x ∈ p.d.strip p.D p.r p.I.start p.I.length := by
  rw [← p.d.circle_strip p.c p.hd]
  exact p.original.slice_mono (by change p.a ≤ _; linarith [p.pos])
    (by change _ ≤ p.b; linarith [p.pos]) (p.deep_belt hj a b)

theorem deep_disjoint (hj : j ≤ 10) : Disjoint (p.d.ends p.D p.r p.I) (p.deep j) := by
  have sub : p.d.ends p.D p.r p.I ⊆ p.d.belt p.D p.r := by
    apply Finset.union_subset
    all_goals exact Finset.inter_subset_inter (Finset.Subset.refl _) (Disk.band_subset ..)
  refine Finset.disjoint_left.mpr fun x hx hy ↦ ?_
  apply Finset.disjoint_left.mp (p.d.inner_separate p.c p.hd p.hi) hx
  have w : shortWidth p.r ≤ p.w/2 := short_le _
  exact p.original.slice_mono (by change p.a+_ ≤ _; linarith [p.pos])
    (by change _ ≤ p.b-_; linarith [p.pos]) (p.deep_belt hj hy (sub hx))

theorem deep_patch (hj : j ≤ 10) :
    patch p.d.inside (p.deep j) (p.r*p.r) ⊆ p.deep (j+1) := by
  rw [show p.r*p.r = 1*(p.r*p.r) by omega,deep,deep,← Nat.add_assoc]
  exact p.grow_sites _ (by omega) (by decide) _ _

end Onsiteability.Passage
