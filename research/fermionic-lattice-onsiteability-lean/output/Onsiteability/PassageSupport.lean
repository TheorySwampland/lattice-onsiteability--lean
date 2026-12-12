import Onsiteability.Passage

/-! # Common support and propagation estimates in a passage -/

noncomputable section
namespace Onsiteability.Passage
open scoped Classical
variable {p : Passage} {i j k : ℕ} {x y a b : ℝ} {u v : U}

theorem to_slice (p : Passage) {l : ℕ} (h : l ≤ 1000) (hj : j ≤ l) (x y : ℝ) :
    p.sites j x y ⊆ (p.d.circle p.c (p.large.lower (p.radius_le h))).slice
      (x-j*p.w) (y+j*p.w) := by
  let hd := p.large.lower (p.radius_le h)
  rw [show y+j*p.w = x-j*p.w + (y-x+2*(j*p.w)) by ring,p.d.circle_strip]
  have e := p.d.strip_widen p.D (show p.radius j ≤ p.radius l from Nat.mul_le_mul_right _ hj)
    (x-j*p.w) (y-x+2*(j*p.w))
  rw [← p.radius_cast j] at e ⊢
  exact e

theorem sites_mono (p : Passage) (hj : j ≤ k) (ha : a ≤ x) (hb : y ≤ b) :
    p.sites j x y ⊆ p.sites k a b := by
  have e : (p.radius j:ℝ) ≤ p.radius k := by exact_mod_cast (Nat.mul_le_mul_right
    (bufferNat p.r) hj)
  intro z hz
  simp only [sites,Cut.expanded,Finset.mem_inter,Disk.thick,Disk.band,Finset.mem_filter] at hz ⊢
  obtain ⟨v,t,n,hn,hn'⟩ := hz
  exact ⟨v,Disk.collar_mono (Nat.mul_le_mul_right _ hj) t,n,by linarith,by linarith⟩

theorem grow_sites (p : Passage) (j : ℕ) (hj : j+1 ≤ 1000) (hk : k ≤ 12) (x y : ℝ) :
    patch p.d.inside (p.sites j x y) (k*(p.r*p.r)) ⊆ p.sites (j+1) x y := by
  let s := p.d.circle p.c (p.large.lower (p.radius_le hj))
  have e : p.radius j + 8*(k*(p.r*p.r)) ≤ p.radius (j+1) := by
    have q := Nat.mul_le_mul_right (p.r*p.r) hk
    have g : 8*(12*(p.r*p.r)) ≤ bufferNat p.r := by unfold bufferNat; nlinarith
    unfold radius
    rw [Nat.add_mul]
    omega
  have b : 8*(↑(k*(p.r*p.r):ℕ):ℝ) ≤ p.w := by
    have v : (p.radius j:ℝ) + 8*(↑(k*(p.r*p.r):ℕ):ℝ) ≤ p.radius (j+1) := by exact_mod_cast e
    rw [p.radius_cast,p.radius_cast,Nat.cast_succ] at v
    linarith
  intro z hz
  obtain ⟨a,m,hm,t⟩ := mem_patch.mp hz
  have h₁ := p.to_slice hj (Nat.le_succ j) x y hm
  have h₂ : z ∈ s.active := Finset.mem_inter.mpr ⟨a,Disk.collar_close
    (Disk.band_subset _ _ _ _ (Finset.mem_inter.mp hm).2) t e⟩
  have g := (p.d.circle_step p.c (p.large.lower (p.radius_le hj)) _).moved b h₁ h₂ t
  rw [← p.as_slice hj,Nat.cast_succ]
  exact s.slice_mono (by linarith) (by linarith) g

theorem Local.grow (h : p.Local j x y u) (hk : j ≤ k) (ha : a ≤ x) (hb : y ≤ b) :
    p.Local k a b u := LocalEven.mono h (Finset.sup_mono (p.sites_mono hk ha hb))

theorem Local.raise (h : p.Local j x y u) (hk : j ≤ k) : p.Local k x y u :=
  h.grow hk le_rfl le_rfl

theorem Local.inv (h : p.Local j x y u) : p.Local j x y u⁻¹ := LocalEven.inv h

theorem Local.mul (h : p.Local j x y u) (f : p.Local j x y v) : p.Local j x y (u*v) :=
  LocalEven.mul h f

theorem Motion.move (h : p.Motion k u) (hk : k ≤ 12) (q : p.Local j x y v) (e : j+1 ≤ 1000) :
    p.Local (j+1) x y (act u v) :=
  (Bidirectional.transport h p.geo (p.sub j x y) q).mono
    (Finset.sup_mono (p.grow_sites j e hk x y))

theorem Motion.inv (h : p.Motion k u) : p.Motion k u⁻¹ := Bidirectional.inv h

theorem Motion.mul (h : p.Motion k u) (g : p.Motion j v) : p.Motion (k+j) (u*v) := by
  rw [Motion,Nat.add_mul]
  exact Bidirectional.mul h g p.geo

theorem Motion.conj (h : p.Motion k u) (g : p.Motion j v) : p.Motion (k+j+k) (act u v) :=
  (h.mul g).mul h.inv

end Onsiteability.Passage
