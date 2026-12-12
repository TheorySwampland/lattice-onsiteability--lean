import Onsiteability.IntervalMargin

/-!
# Physical propagation for a cap in the entire disk

The radius of a cap may be greater than the width of the original
active belt. The site net stays fixed while the cap grows.
-/

noncomputable section
namespace Onsiteability
open scoped Classical

variable {D : Disk} {r j k R : ℕ} {d : Cut} {x y : Site} {a : ℝ}

def bufferNat (r : ℕ) : ℕ := 100*(r+1)^2

@[simp] theorem bufferNat_cast (r : ℕ) : (bufferNat r : ℝ) = buffer r := by
  simp [bufferNat,buffer]

theorem Disk.collar_close (hx : x ∈ D.collar r) (t : close j x y) (h : r+8*j ≤ R) :
    y ∈ D.collar R := by
  obtain ⟨p,q⟩ := Finset.mem_sdiff.mp hx
  rw [outer,mem_sites] at p
  rw [core,mem_sites,not_le] at q
  have b : (r:ℝ)+8*j ≤ R := by exact_mod_cast h
  have f := abs_norm_sub_norm_le (position x-D.center) (position y-D.center)
  rw [sub_sub_sub_cancel_right] at f
  obtain ⟨e,v⟩ := abs_le.mp (f.trans (close_norm t))
  rw [collar,Finset.mem_sdiff,outer,core,mem_sites,mem_sites,not_le]
  constructor <;> linarith

theorem Disk.cap_close (hx : x ∈ D.cap r a) (t : close j x y) (h : r+8*j ≤ R)
    (m : 2*(R:ℝ) ≤ D.radius) : y ∈ D.cap R a := by
  rw [cap,band,Finset.mem_filter] at hx ⊢
  obtain ⟨b,i,hi,ui⟩ := hx
  have c := collar_close b t h
  refine ⟨c,?_⟩
  have p := (abs_le.mp (in_collar (collar_mono (show r ≤ R by omega) b))).1
  have q := (abs_le.mp (in_collar c)).1
  obtain ⟨v,hv⟩ := angular_near (position x-D.center) (position y-D.center)
    (by linarith : 0 ≤ D.radius) (by linarith) (by linarith)
  rw [sub_sub_sub_cancel_right] at hv
  have z : |D.radius * (position x-D.center).arg + (i:ℝ)*D.circumference -
      (D.radius * (position y-D.center).arg + ((i+v:ℤ):ℝ) * D.circumference)| ≤ 8*j := by
    rw [show D.radius * (position x-D.center).arg + (i:ℝ)*D.circumference -
          (D.radius * (position y-D.center).arg + ((i+v:ℤ):ℝ)*D.circumference) =
        D.radius * ((position x-D.center).arg - (position y-D.center).arg - v*(2*Real.pi)) by
          rw [Int.cast_add,circumference]; ring]
    linarith [close_norm t]
  obtain ⟨l,u⟩ := abs_le.mp z
  have e : (r:ℝ)+8*j ≤ R := by exact_mod_cast h
  refine ⟨i+v,?_⟩
  dsimp at hi ui ⊢
  constructor <;> linarith

theorem Cut.patch_cap (h : r+8*j ≤ R) (m : 2*(R:ℝ) ≤ D.radius) :
    patch d.inside (d.capSites D r a) j ⊆ d.capSites D R a := by
  intro y hy
  obtain ⟨v,x,hx,t⟩ := mem_patch.mp hy
  exact Finset.mem_inter.mpr ⟨v,Disk.cap_close (Finset.mem_inter.mp hx).2 t h m⟩

variable {n : Site → Region} {A : Finset Site} {u v : U}

theorem Bidirectional.widen (b : Bidirectional n A j u) (h : j ≤ k) :
    Bidirectional n A k u := ⟨b.localEven,b.forward.widen h,b.backward.widen h⟩

theorem Bidirectional.act (b : Bidirectional n A j u) (c : Bidirectional n A k v)
    (g : Geometric n) : Bidirectional n A (j+k+j) (Onsiteability.act u v) :=
  (b.mul c g).mul b.inv g

theorem Bidirectional.at_cap (b : Bidirectional n d.inside j u) (g : Geometric n)
    (v' : LocalEven ((d.capSites D r a).sup n) v)
    (h : r+8*j ≤ R) (m : 2*(R:ℝ) ≤ D.radius) :
    LocalEven ((d.capSites D R a).sup n) (Onsiteability.act u v) := by
  have sub : d.capSites D r a ⊆ d.inside := Finset.inter_subset_left
  have f := b.forward.patch g b.localEven sub _ v'.1
  exact ⟨localAlg_mono (Finset.sup_mono (Cut.patch_cap h m)) f,
    (Cut.preserves_even b.localEven.2 _).trans (congrArg (conjugate u) v'.2)⟩

end Onsiteability
