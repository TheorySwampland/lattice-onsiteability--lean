import Onsiteability.SquareFlow

/-!
# Equations (5) and (6) for one fixed table and all large square faces

The positive tables are chosen before the face size. The temporary
large torus used for the actual gates may depend on that face.
-/

noncomputable section
namespace Onsiteability
open Tangent

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {f : Family G} {s : Section e}

def SquareTable (s : Section e) (f : Family G) : Prop :=
  ∃ m r : ℕ, 3*m*(3*m) ≤ r ∧
    ∃ (ρ : B → ℚ) (j : B → B → ℚ),
      (∀ g, 0 < ρ g) ∧ ρ 1 = 1 ∧ (∀ g, IndexSquare (ρ g)) ∧
      (∀ g h, 0 < j g h) ∧ (∀ g h, ρ g * ρ h * j g h = ρ (g*h)) ∧
      ∀ n ≥ threshold (bufferNat r), ∀ pn : 0 < n, ∃ N,
        ∀ L, Compatible f.cell.q N L →
          f.Gates s L m (square n) ∧ ∀ g h,
          let u := f.theta s L (square n) g h
          let z := boundary n r f.cell pn
          LocalEven z.whole u ∧ z.Range u (buffer r/10) ∧
            ∀ t, z.flow u (buffer r/10) t = j g h

theorem DiskTable.square_table (H : DiskTable s f) : SquareTable s f := by
  obtain ⟨k,m,km,H⟩ := H
  let r := m+16*(m*m)
  have a : 3*margin k*(3*margin k) ≤ r := by unfold r; nlinarith
  have b : 8*(↑(3*(margin k*margin k):ℕ):ℝ) ≤ buffer r/10 := by
    apply Cut.comparison_scale
    unfold r
    gcongr
  let J := threshold (bufferNat r)
  have hd : (disk J).Large r := large_disk le_rfl
  let t := (plainCut (disk J)).circle f.cell hd
  obtain ⟨u,V,ρ,⟨pos,one,shape,law⟩,_⟩ := H r le_rfl (disk J) hd
  obtain ⟨L₀,h₀⟩ := compatible_large f.cell.positive u
  let j := fun g h ↦ t.flow (f.theta s L₀ ((disk J).sites 0) g h) (buffer r/10) 0
  refine ⟨margin k,r,a,ρ,j,pos,one,shape,fun _ _ ↦ t.flow_pos _ _ _,
    fun g h ↦ law L₀ h₀ g h 0,fun n hn pn ↦ ?_⟩
  obtain ⟨D,d,S⟩ := enclose ((disk J).sites 0 ∪ square n) r
  obtain ⟨x,F,_⟩ := H r le_rfl D d
  refine ⟨max u x,fun L hL ↦ ?_⟩
  obtain ⟨ul,xl⟩ := max_le_iff.mp hL.2.1
  obtain ⟨_,gate,_,_,U⟩ := F L ⟨hL.1,xl,hL.2.2⟩
  obtain ⟨_,_,_,eq,W⟩ := V L ⟨hL.1,ul,hL.2.2⟩
  have sub : square n ⊆ D.core r := Finset.subset_union_right.trans S
  have q : square n ⊆ D.sites 0 := sub.trans (D.plain_valid r).1
  have sub' : (disk J).sites 0 ⊆ D.sites 0 :=
    (Finset.subset_union_left.trans S).trans (D.plain_valid r).1
  have v : f.Gates s L (margin k) (D.sites 0) := gate
  have vc := v.sub q
  refine ⟨vc,fun g h ↦ ?_⟩
  have loc := Tangent.support v sub a g h (U g h).1
  have ran := boundary_range vc pn (enough hn).2 b g h loc
  refine ⟨loc,ran,fun y ↦ ?_⟩
  have same := all_cuts (n := J) le_rfl hn a v sub' q g h (W g h).2 ran 0 y
  rw [eq L₀ h₀] at same
  exact same.symm

theorem Vanishing.square_table [Finite B] (v : Vanishing s f) (he : Central e)
    (h : Admissible e f) : SquareTable s f :=
  (v.disk_table he h).square_table

end Onsiteability
