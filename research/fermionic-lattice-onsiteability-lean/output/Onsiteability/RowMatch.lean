import Onsiteability.Sandwich

/-! # Identical local rows of the two fermionic ordering forms -/

noncomputable section
namespace Onsiteability.Face.Reset
open Density Interaction Texture Density.Texture SignWord

variable {M N s r t a : ℕ} [NeZero M] [NeZero N] {i : Square M} {j : Square N}
  {w A B : U} {net : Site → Region}
  {u : Edge (Square M) → U} {v : Edge (Square N) → U}
  {f f' : Edges (Square M)} {g g' : Edges (Square N)}

def edgeIndex (N : ℕ) : Square N × Bool ≃ Edge (Square N) := Equiv.prodComm _ _

def edgePair (i : Square M) (j : Square N) (r : ℕ) (x : Edge (Square M)) (y : Edge (Square N)) :=
  ∃ z ∈ box r, ∃ b, x = (b,i+reduce M z) ∧ y = (b,j+reduce N z)

def SameEdges (i : Square M) (j : Square N) (r : ℕ)
    (f : Edges (Square M)) (g : Edges (Square N)) :=
  ∀ x y, edgePair i j r x y → f x = g y

theorem box_add {x y : Site} (h : x ∈ box r) (k : y ∈ box t) : x+y ∈ box (r+t) := by
  rw [mem_box] at h k ⊢
  simp only [Prod.fst_add,Prod.snd_add]
  omega

omit [NeZero M] [NeZero N] in
theorem SameEdges.at_offset (h : SameEdges i j (r+1) f g) {z : Site} (hz : z ∈ box r) (b : Bool)
    {x : Site} (hx : x ∈ box 1) :
    f (b,i+reduce M z+reduce M x) = g (b,j+reduce N z+reduce N x) :=
  h _ _ ⟨z+x,box_add hz hx,b,by rw [map_add,add_assoc],by rw [map_add,add_assoc]⟩

theorem SameEdges.row (h : SameEdges i j (r+1) f g) {z : Site} (hz : z ∈ box r) (b : Bool) :
    form (X M) (Y M) (atom (b,i+reduce M z)) f =
      form (X N) (Y N) (atom (b,j+reduce N z)) g := by
  have a (k) : f (k,i+reduce M z) = g (k,j+reduce N z) := by
    simpa using h.at_offset hz k (x := 0) (by simp [mem_box])
  have c (k) : f (k,i+reduce M z-X M) = g (k,j+reduce N z-X N) := by
    simpa only [sub_eq_add_neg,map_neg,X] using h.at_offset hz k (x := -ex) (by simp [mem_box,ex])
  have m : f (false,i+reduce M z-X M+Y M) = g (false,j+reduce N z-X N+Y N) := by
    simpa only [sub_eq_add_neg,map_neg,map_add,X,Y,add_assoc] using
      h.at_offset hz false (x := -ex+ey) (by simp [mem_box,ex,ey])
  have p := h.at_offset hz false (x := ey) (by simp [mem_box,ey])
  rw [form_atom,form_atom]
  simp only [Texture.row,E,Texture.N,a,c,m]
  simpa only [Y] using congrArg (fun x ↦ if b then
    g (true,j+reduce N z) + g (true,j+reduce N z-X N) + (g (false,j+reduce N z) + x) +
      (g (false,j+reduce N z-X N) + g (false,j+reduce N z-X N+Y N))
    else g (false,j+reduce N z) + x) p

theorem edge_link (p : 2*(r+1) < M) (q : 2*(r+1) < N)
    (h : Translated (edgeIndex M) (edgeIndex N) i j r w u v) (k : Offsets r Bool) :
    RowLink (edgePair i j (r+1)) (form (X M) (Y M)) (form (X N) (Y N)) u v w
      (index (edgeIndex M) i k) (index (edgeIndex N) j k) := by
  have d := box_mono (Nat.le_succ r) k.1.property
  refine ⟨⟨_,d,k.2,rfl,rfl⟩,?_,h _ k.1.property _,fun _ _ t ↦ SameEdges.row t k.1.property k.2⟩
  rintro _ _ ⟨z,hz,b,rfl,rfl⟩
  change (b,i+reduce M z) = (k.2,i+reduce M k.1.val) ↔
    (b,j+reduce N z) = (k.2,j+reduce N k.1.val)
  simp only [Prod.mk.injEq,add_right_inj]
  exact and_congr_right fun _ ↦ ⟨fun e ↦ congrArg _ (rep_unique p hz d e),
    fun e ↦ congrArg _ (rep_unique q hz d e)⟩

end Onsiteability.Face.Reset
