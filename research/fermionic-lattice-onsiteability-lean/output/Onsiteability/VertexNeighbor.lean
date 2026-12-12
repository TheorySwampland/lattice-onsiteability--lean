import Onsiteability.GradedTable

/-!
# The four incident labels, including corners at periodic seams

For each point in an edge arena, both incident tiles contain a point
within the half-width of that arena.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent Relabel

variable {N n a b w : ℕ} {x y : Site} {i j : Grid N} {B : Type}

def around (i : Grid N) (z : Grid N → B) :=
  (z i,z (Side.top.next i),z (Side.right.next i),z (Side.top.next (Side.right.next i)))

def touches (i j : Grid N) : Prop :=
  j = i ∨ j = Side.top.next i ∨ j = Side.right.next i ∨ j = Side.top.next (Side.right.next i)

theorem touches.agree {z z' : Grid N → B} (h : touches i j) (e : around i z = around i z') :
    z j = z' j := by
  simp only [around,Prod.mk.injEq] at e
  rcases h with rfl|rfl|rfl|rfl <;> tauto

theorem around_shift [Group B] {z z' : Grid N → B} (e : around i z = around i z') (g : B) :
    around i (g • z) = around i (g • z') := by
  simp only [around,Prod.mk.injEq] at e
  simp only [around,Pi.smul_apply,e.1,e.2.1,e.2.2.1,e.2.2.2]

theorem corner_offset (h : x ∈ corner n a i) :
    ∃ z : Site, (n:ℤ)-a ≤ z.1 ∧ z.1 < (n:ℤ)+a ∧ -(a:ℤ) ≤ z.2 ∧ z.2 < a ∧ placeAt n i z = x := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨z,t,rfl⟩ := Finset.mem_image.mp hy
  rw [mem_inset] at t
  refine ⟨z+cornerShift n,?_,?_,?_,?_,?_⟩
  · simp only [cornerShift,Prod.fst_add]; omega
  · simp only [cornerShift,Prod.fst_add]; omega
  · simp only [cornerShift,Prod.snd_add]; omega
  · simp only [cornerShift,Prod.snd_add]; omega
  simp only [placeAt,move,wrap_add_wrap,add_right_comm z (cornerShift n)]

theorem corner_touches (pn : 0 < n) (ha : a ≤ n) (h : x ∈ corner n a i) (k : x ∈ tile n j) :
    touches i j := by
  obtain ⟨z,u,v,w,r,rfl⟩ := corner_offset h
  have atTile {l : Grid N} {y : Site} (m : y ∈ square n) (e : placeAt n l y = placeAt n i z) :
      j = l := by
    by_contra ne
    exact Finset.disjoint_left.mp (tiled_apart pn ne) k (Finset.mem_image.mpr ⟨y,m,e⟩)
  have step (d : Side) (l : Grid N) (x : Site) :
      placeAt n (d.next l) (x - shift (2*n) d.axis) = placeAt n l x := by
    rw [← d.next_place,sub_add_cancel]
  by_cases p : z.1 < n
  · by_cases q : z.2 < 0
    · exact Or.inl (atTile (by rw [mem_square]; omega) rfl)
    refine Or.inr (Or.inl (atTile ?_ (step .top i z)))
    simp only [mem_square,Side.axis,shift,Prod.fst_sub,Prod.snd_sub,Nat.cast_mul,
      Nat.cast_ofNat,mul_zero,mul_one]
    omega
  right
  right
  by_cases q : z.2 < 0
  · refine Or.inl (atTile ?_ (step .right i z))
    simp only [mem_square,Side.axis,shift,Prod.fst_sub,Prod.snd_sub,Nat.cast_mul,
      Nat.cast_ofNat,mul_zero,mul_one]
    omega
  refine Or.inr (atTile ?_ ((step .top _ _).trans (step .right i z)))
  simp only [mem_square,Side.axis,shift,Prod.fst_sub,Prod.snd_sub,Nat.cast_mul,
    Nat.cast_ofNat,mul_zero,mul_one]
  omega

theorem around_nearby {z z' : Grid N → B} (pn : 0 < n) (p : 0 < N) (hw : a+w ≤ n)
    (hx : x ∈ corner n a i) (e : around i z = around i z') : Nearby n w x z z' :=
  fun j _ hy q ↦ (corner_touches pn hw
    (corner_cone pn p hw hx (tile_sub pn p j hy) q) hy).agree e

theorem Side.near_tiles (pn : 0 < n) {d : Side} (h : x ∈ d.middle n b a i) :
    (∃ y ∈ tile n i, Near (2*n*N) b x y) ∧
      ∃ y ∈ tile n (d.next i), Near (2*n*N) b x y := by
  obtain ⟨z,m,rfl⟩ := Finset.mem_image.mp h
  have e : ∃ l r : Site, l ∈ square n ∧ r - shift (2*n) d.axis ∈ square n ∧
      close b z l ∧ close b z r := by
    cases d
    · refine ⟨(z.1,-1),(z.1,0),?_⟩
      simp only [rect,Finset.mem_product,Finset.mem_Ico,mem_square,axis,shift,Prod.fst_sub,
        Prod.snd_sub,Nat.cast_mul,Nat.cast_ofNat,mul_zero,mul_one,close] at m ⊢
      omega
    · refine ⟨((n:ℤ)-1,z.2),(n,z.2),?_⟩
      simp only [rect,Finset.mem_product,Finset.mem_Ico,mem_square,axis,shift,Prod.fst_sub,
        Prod.snd_sub,Nat.cast_mul,Nat.cast_ofNat,mul_zero,mul_one,close] at m ⊢
      omega
  obtain ⟨l,r,u,v,k,t⟩ := e
  refine ⟨⟨_,Finset.mem_image_of_mem _ u,k.moved _ _⟩,
    ⟨placeAt n i r,Finset.mem_image.mpr ⟨_,v,?_⟩,t.moved _ _⟩⟩
  rw [← d.next_place,sub_add_cancel]

theorem select_nearby {z z' : Grid N → B} (pn : 0 < n)
    (E : Side → Grid N → B → B → Circuit) (h : Nearby n b x z z')
    (l : Bond N) (hx : x ∈ arena n b a l) :
    select E z l = select E z' l := by
  obtain ⟨⟨y,hy,q⟩,w,hw,t⟩ := Side.near_tiles pn hx
  rw [select,select,h _ y hy q,h _ w hw t]

end Onsiteability.Face
