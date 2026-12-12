import Onsiteability.EdgeTable

/-!
# Simultaneous open-edge arenas on the periodic square tiling

Decode both the direction and the incident face from the unique
half-open tile coordinate, also at either periodic seam.
-/

noncomputable section
namespace Onsiteability.Face
open Tangent
open scoped Classical

abbrev Bond (N : ℕ) := Side × Grid N

def bonds (N : ℕ) := ({Side.top,Side.right} : Finset Side) ×ˢ (Finset.univ : Finset (Grid N))

def arena (n b a : ℕ) {N : ℕ} (e : Bond N) := e.1.middle n b a e.2

variable {n N a b k : ℕ} {x : Site} {i l : Grid N} {d : Side}

theorem mem_bonds (e : Bond N) : e ∈ bonds N := by
  rcases e with ⟨d,i⟩
  cases d <;> simp [bonds]

namespace Side

theorem inc_inj : Function.Injective (inc (N := N)) := by
  intro i l h
  apply Fin.ext
  have e := congrArg Fin.val h
  unfold inc at e
  split_ifs at e <;> simp only at e <;> omega

theorem next_inj (d : Side) : Function.Injective (fun i : Grid N ↦ d.next i) := by
  intro i l h
  cases d <;> simp only [next,Prod.mk.injEq] at h
  · exact Prod.ext h.1 (inc_inj h.2)
  · exact Prod.ext (inc_inj h.1) h.2

theorem prev (d : Side) (i : Grid N) : ∃ l, d.next l = i :=
  Finite.surjective_of_injective d.next_inj i

theorem middle_mono (h : k ≤ a) :
    d.middle n b a i ⊆ d.middle n b k i := by
  apply Finset.image_mono
  intro y hy
  cases d <;> simp only [rect,Finset.mem_product,Finset.mem_Ico] at hy ⊢ <;> omega

def incident (d : Side) (i : Grid N) (out : Bool) := if out then d.next i else i

def decode (n b : ℕ) (x : Site) : Side × Bool :=
  if -(b:ℤ) ≤ x.2 then (top,false)
  else if x.2 < -2*(n:ℤ)+b then (top,true)
  else if (n:ℤ)-b ≤ x.1 then (right,false)
  else (right,true)

theorem locate (h : b ≤ a) (p : a ≤ n) (hx : x ∈ d.middle n b a i) :
    ∃ (y : Site) (out : Bool), y ∈ frame n b ∧ decode n b y = (d,out) ∧
      placeAt n (d.incident i out) y = x := by
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
  have same : placeAt n (d.incident i true) (z - shift (2*n) d.axis) = placeAt n i z := by
    change placeAt n (d.next i) _ = _
    rw [← d.next_place,sub_add_cancel]
  cases d <;> simp only [rect,Finset.mem_product,Finset.mem_Ico] at hz
  · by_cases t : z.2 < 0
    · exact ⟨z,false,by rw [frame,Finset.mem_sdiff,mem_square,mem_inset]; omega,
        ite_eq_left (by omega),rfl⟩
    refine ⟨_,true,?_,?_,same⟩ <;>
      simp only [frame,Finset.mem_sdiff,mem_square,mem_inset,decode,axis,shift,Prod.fst_sub,
        Prod.snd_sub,Nat.cast_mul,Nat.cast_ofNat,mul_zero,mul_one]
    · omega
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
  by_cases t : z.1 < n
  · refine ⟨z,false,by rw [frame,Finset.mem_sdiff,mem_square,mem_inset]; omega,?_,rfl⟩
    unfold decode
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)]
  refine ⟨_,true,?_,?_,same⟩ <;>
    simp only [frame,Finset.mem_sdiff,mem_square,mem_inset,decode,axis,shift,Prod.fst_sub,
      Prod.snd_sub,Nat.cast_mul,Nat.cast_ofNat,mul_zero,mul_one]
  · omega
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]

end Side

theorem arena_strip (h : b ≤ a) (p : a ≤ n) (e : Bond N) :
    arena n b a e ⊆ strip n N b := by
  intro x hx
  obtain ⟨y,t,hy,_,eq⟩ := Side.locate h p hx
  exact strip_in _ (Finset.mem_image.mpr ⟨_,hy,eq⟩)

theorem arena_disjoint (pn : 0 < n) (h : b ≤ a) (p : a ≤ n)
    {e f : Bond N} (v : e ≠ f) : Disjoint (arena n b a e) (arena n b a f) := by
  rcases e with ⟨d,i⟩
  rcases f with ⟨c,l⟩
  refine Finset.disjoint_left.mpr fun x hx rx ↦ ?_
  obtain ⟨y,t,hy,u,eq⟩ := Side.locate h p (show x ∈ d.middle n b a i from hx)
  obtain ⟨z,r,hz,w,es⟩ := Side.locate h p (show x ∈ c.middle n b a l from rx)
  have m := (Finset.mem_sdiff.mp hy).1
  have s := (Finset.mem_sdiff.mp hz).1
  obtain rfl := unique_offset m s (eq.trans es.symm)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (u.symm.trans w)
  have a' : d.incident i t = d.incident l t := by
    by_contra ne
    exact Finset.disjoint_left.mp (tiled_apart pn ne)
      (Finset.mem_image.mpr ⟨_,m,eq⟩) (Finset.mem_image.mpr ⟨_,s,es⟩)
  have q : i = l := by
    cases t
    · exact a'
    · exact d.next_inj a'
  exact v (congrArg (Prod.mk d) q)

end Onsiteability.Face
