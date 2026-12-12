import Onsiteability.OpenCircuit

/-! # Implement a measured edge on the actual rectangular torus strip -/

noncomputable section
namespace Onsiteability.Face.Side
open Tangent CircleNet

variable {n N M b J : ℕ} {d : Side} {i : Grid N} {x : Site}

theorem from_middle {a : ℕ} (ha : a ≤ n) (h : x ∈ d.middle n b a i) :
    ∃ y, span (n-a) b y ∧ x = d.point n i y := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
  refine ⟨d.orient (z - d.origin n),?_,?_⟩
  · cases d <;> simp [rect,origin,orient,span,inside] at hz ⊢ <;> omega
  rw [point_eq,orient_twice,sub_add_cancel]

theorem interior_window (d : Side) (i : Grid N) (pn : 0 < n) (p : 3 ≤ N)
    (pm : 0 < M) (size : M+b ≤ n) (width : 0 < J) (room : 6*(J*J) ≤ M) :
    d.middle n b (n-M+6*(J*J)) i ⊆ (d.circle n b pm i).slice
      (6*((J:ℝ)*J)) (2*M-6*((J:ℝ)*J)) := by
  intro x hx
  obtain ⟨y,h,rfl⟩ := from_middle (by omega) hx
  have k := h
  unfold span inside at k
  have v : span M b y := by unfold span inside; omega
  have t : span n b y := by unfold span inside; omega
  have u := box_subset (box_room pn p (Nat.zero_le n))
  rw [Nat.add_zero] at u
  have z := u (span_box t le_rfl (by omega))
  rw [reading_slice pm d i n b (by positivity) (by linarith [sq_nonneg (J:ℝ)]),chart_point d i z]
  refine ⟨point_strip d i t (by omega),v,?_,?_⟩
  · exact_mod_cast (show 6*((J:ℤ)*J) ≤ y.1 + M by omega)
  · exact_mod_cast (show y.1 + (M:ℤ) < 2*M-6*((J:ℤ)*J) by omega)

theorem layout (d : Side) (i : Grid N) (pn : 0 < n) (p : 3 ≤ N)
    (pm : 0 < M) (pb : 0 < b) (size : M+b ≤ n) (width : 0 < J) (room : 12*(J*J) ≤ M)
    (c : Cell) (D : ℕ) (B : Type) :
    (measured (d.circle n b pm i) c D).Straight (RegularNet.slot B 2) (2*n*N)
      (gateBound b J) ((J:ℝ)*J) := by
  have g : (1:ℝ) ≤ J := by exact_mod_cast width
  have k : 12*((J:ℝ)*J) ≤ M := by exact_mod_cast room
  refine ⟨by positivity,by change 24*((J:ℝ)*J) ≤ 2*M; linarith,gate_ge ..,
    (balanced_geo c D B).separated,?_,?_,?_⟩
  · exact Finset.disjoint_sup_left.mpr fun x _ ↦ Finset.disjoint_sup_right.mpr fun y _ ↦
      balanced_fresh c D B x y
  · intro a z ha hz h
    exact window_small d i pn p pm ha hz (by linarith [sq_nonneg (J:ℝ)])
  intro a z ha hz h
  obtain ⟨x,hx⟩ := window_site d i pn p pm pb size ha hz (by nlinarith)
  exact (show (RegularNet.slot B 2 x).1.Nonempty from ⟨_,Finset.mem_singleton_self _⟩).mono
    (Finset.le_sup (f := RegularNet.slot B 2) hx).1

theorem implementation (pn : 0 < n) (p : 3 ≤ N) (pm : 0 < M) (pb : 0 < b)
    (size : M+b ≤ n) (width : 0 < J) (room : 12*(J*J) ≤ M)
    {c : Cell} {D : ℕ} (B : Type) {u : U}
    (h : (measured (d.circle n b pm i) c D).Reads u ((J:ℝ)*J) 1) :
    ∃ C : Circuit, C.length = 4 ∧
      ValidCircuit (balanced c D B) (d.middle n b (n-M) i) (2*n*N) (gateBound b J) C ∧
      Cut.AgreesOn (value C) u ((d.middle n b (n-M+6*(J*J)) i).sup (balanced c D B)) := by
  obtain ⟨C,l,v,k⟩ := (layout d i pn p pm pb size width room c D B).four h
  have a := window_middle d i pn (by omega) pm (by omega)
    (b := b) (a := (J:ℝ)*J) (c := 2*(M:ℝ)-(J:ℝ)*J) (by positivity) (by nlinarith)
  have e := interior_window (b := b) d i pn p pm size width (by omega)
  exact ⟨C,l,v.enlarge (Finset.coe_subset.mpr a),fun _ hx ↦
    k _ (localAlg_mono (Finset.sup_mono (f := balanced c D B) e) hx)⟩

end Onsiteability.Face.Side
