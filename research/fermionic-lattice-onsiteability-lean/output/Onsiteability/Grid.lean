import Onsiteability.Window

/-!
# A uniform coloring of periodic square patches

A patch centered at p is the wrap of the translate of a fixed finite box.
Two centers of the same color differ by the color period in each coordinate.
This separates the patches even at the seam if the physical side is a
multiple of that period. The number of colors does not grow with the torus.
-/

namespace Onsiteability

theorem wrapCoord_mem {L : ℕ} (h : 0 < L) (z : ℤ) : wrapCoord L z ∈ segment L := by
  have hpos : 0 < (L : ℤ) := by exact_mod_cast h
  rw [mem_segment, wrapCoord]
  have hu := Int.emod_lt_of_pos (z + (L : ℤ)/2) hpos
  have hl := Int.emod_nonneg (z + (L : ℤ)/2) hpos.ne'
  omega

theorem wrap_mem {L : ℕ} (h : 0 < L) (z : Site) : wrap L z ∈ torus L :=
  Finset.mem_product.mpr ⟨wrapCoord_mem h _, wrapCoord_mem h _⟩

theorem wrap_eq_add (L : ℕ) (x : Site) : ∃ z, x = wrap L x + shift L z := by
  obtain ⟨a,ha⟩ := wrapCoord_eq_add L x.1
  obtain ⟨b,hb⟩ := wrapCoord_eq_add L x.2
  exact ⟨(a,b),Prod.ext ha hb⟩

theorem wrap_add_wrap (L : ℕ) (x y : Site) :
    wrap L (wrap L x + y) = wrap L (x+y) := by
  obtain ⟨k,hk⟩ := wrap_eq_add L x
  calc
    _ = wrap L (wrap L x + y + shift L k) := (wrap_add_period _ _ _).symm
    _ = _ := by rw [add_right_comm, ← hk]

theorem shift_mul (a b : ℕ) (z : Site) : shift (a*b) z = shift a (shift b z) := by
  simp [shift, mul_assoc]

theorem shift_add (a : ℕ) (x y : Site) : shift a (x+y) = shift a x + shift a y := by
  ext <;> simp [shift,mul_add]

theorem wrap_smaller {m L : ℕ} (h : m ∣ L) (x : Site) :
    wrap m (wrap L x) = wrap m x := by
  obtain ⟨k,rfl⟩ := h
  obtain ⟨z,hz⟩ := wrap_eq_add (m*k) x
  conv_rhs => rw [hz,shift_mul]
  rw [wrap_add_period]

/-- Square support centered at the specified lifted location. -/
def window (L r : ℕ) (p : Site) : Finset Site :=
  (box r).image (fun x ↦ wrap L (p + x))

theorem window_nonempty (L r : ℕ) (p : Site) : (window L r p).Nonempty :=
  ⟨_, Finset.mem_image_of_mem _ (show (0 : Site) ∈ box r from mem_box.mpr (by simp))⟩

theorem window_subset {L : ℕ} (hp : 0 < L) (r : ℕ) (p : Site) :
    window L r p ⊆ torus L := by
  intro y hy
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hy
  exact wrap_mem hp _

theorem window_small (L r : ℕ) (p : Site) : Small L (2*r) (window L r p) := by
  intro x hx y hy
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨u,hu⟩ := wrap_eq_add L (p+a)
  obtain ⟨v,hv⟩ := wrap_eq_add L (p+b)
  have he : wrap L (p+a) - (wrap L (p+b) + shift L (v-u)) = a-b := by
    have hshift : shift L (v-u) = shift L v - shift L u := by
      ext <;> simp [shift, mul_sub]
    rw [hshift, eq_sub_iff_add_eq.mpr hu.symm, eq_sub_iff_add_eq.mpr hv.symm]
    abel
  obtain ⟨ha₁,ha₂⟩ := mem_box.mp ha
  obtain ⟨hb₁,hb₂⟩ := mem_box.mp hb
  refine ⟨v-u, ?_, ?_⟩
  · rw [← Prod.fst_sub, he, Prod.fst_sub]
    omega
  · rw [← Prod.snd_sub, he, Prod.snd_sub]
    omega

theorem window_enlarge {a k : ℕ} {d : Site} (hd : d ∈ box k) (L q : ℕ) (p : Site) :
    window L a (p + shift q d) ⊆ window L (a + q*k) p := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  refine Finset.mem_image.mpr ⟨x + shift q d,translated_mem_box hx hd,?_⟩
  rw [add_right_comm, add_assoc]

theorem window_disjoint {r L : ℕ} {p q : Site} (h : (2*r+1) ∣ L)
    (hne : wrap L p ≠ wrap L q) (hc : wrap (2*r+1) p = wrap (2*r+1) q) :
    Disjoint (window L r p) (window L r q) := by
  apply Finset.disjoint_left.mpr
  intro z hz hw
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hw
  let m := 2*r+1
  have smaller : wrap m (p+x) = wrap m (q+y) := by
    rw [← wrap_smaller h, ← he, wrap_smaller h]
  have hsame : wrap m (q+x) = wrap m (q+y) := by
    rw [← smaller, ← wrap_add_wrap m q x, ← hc, wrap_add_wrap]
  have hxy := congrArg (fun a ↦ wrap m (a + -q)) hsame
  rw [wrap_add_wrap, wrap_add_wrap, add_right_comm, add_right_comm q y,
    add_neg_cancel, zero_add, zero_add, wrap_of_mem hx, wrap_of_mem hy] at hxy
  subst y
  apply hne
  have hc' := congrArg (fun a ↦ wrap L (a + -x)) he.symm
  simpa only [wrap_add_wrap, add_neg_cancel_right] using hc'

/-- Index of a coarse site in the nonnegative fundamental square. -/
abbrev Grid (n : ℕ) := Fin n × Fin n

def gridPoint {n : ℕ} (i : Grid n) : Site := ((i.1.val : ℤ), (i.2.val : ℤ))

theorem wrapCoord_nonnegative_inj {L : ℕ} {x y : ℤ}
    (hx : 0 ≤ x) (hx' : x < L) (hy : 0 ≤ y) (hy' : y < L)
    (he : wrapCoord L x = wrapCoord L y) : x = y := by
  have aux (t : ℤ) (h : 0 ≤ t) (h' : t < L) : wrapCoord L t % L = t := by
    obtain ⟨k,hk⟩ := wrapCoord_eq_add L t
    calc
      _ = (wrapCoord L t + (L : ℤ)*k) % L := (Int.add_mul_emod_self_left _ _ _).symm
      _ = t := by rw [← hk, Int.emod_eq_of_lt h h']
  exact (aux x hx hx').symm.trans ((congrArg (· % (L : ℤ)) he).trans (aux y hy hy'))

theorem grid_injective {D n : ℕ} (hd : 0 < D) :
    Function.Injective (fun i : Grid n ↦ wrap (D*n) (shift D (gridPoint i))) := by
  have aux (i j : Fin n)
      (he : wrapCoord (D*n) ((D : ℤ)*i.val) = wrapCoord (D*n) ((D : ℤ)*j.val)) : i = j := by
    have h₁ : (D : ℤ) * i.val < ↑(D*n) := by exact_mod_cast Nat.mul_lt_mul_of_pos_left i.isLt hd
    have h₂ : (D : ℤ) * j.val < ↑(D*n) := by exact_mod_cast Nat.mul_lt_mul_of_pos_left j.isLt hd
    have hv := wrapCoord_nonnegative_inj (by positivity) h₁ (by positivity) h₂ he
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left hd (by exact_mod_cast hv))
  intro i j he
  exact Prod.ext (aux _ _ (congrArg Prod.fst he)) (aux _ _ (congrArg Prod.snd he))

end Onsiteability
