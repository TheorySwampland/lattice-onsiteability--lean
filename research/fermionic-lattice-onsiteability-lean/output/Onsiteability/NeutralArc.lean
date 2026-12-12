import Onsiteability.NeutralCone

/-! # Split a neutral annular circuit into the three prescribed physical arcs -/

noncomputable section
namespace Onsiteability
open Cut
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {R : Region} {p : Resolution R I}
  {K : J → Region} {D : Disk} {A : Arc} {d : Cut} {s : CircleNet} {n : Site → Region}
  {L r m j k : ℕ} {a b t e w : ℝ} {u v z : U}

theorem CircleNet.slice_start (s : CircleNet) (a : ℝ) : s.slice a (a+s.period) = s.active := by
  refine Finset.Subset.antisymm (s.slice_sub ..) (fun x hx ↦ ?_)
  obtain ⟨k,⟨h,g⟩,_⟩ := existsUnique_sub_zsmul_mem_Ico s.pos (s.coord x) a
  rw [zsmul_eq_mul] at h g
  refine s.mem.mpr ⟨hx,-k,?_⟩
  rw [lift,Int.cast_neg,neg_mul,← sub_eq_add_neg]
  exact ⟨h,g⟩

theorem NeutralOn.split (q : NeutralOn p K n (s.slice a b) L r u)
    (sep : Separated n) (h : s.Step L r e) (he : 0 ≤ e) (hw : (r:ℝ)*e ≤ w)
    (lt : a ≤ t) (gt : t ≤ b) :
    ∃ P Q, NeutralOn p K n (s.slice (a-w) (t+w)) L r P ∧
      NeutralOn p K n (s.slice t b) L r Q ∧ u = P*Q := by
  obtain ⟨C,v,c,rfl⟩ := q
  have H := h.cone a t he hw (C := C) v.1
  have y : LightCone L r (s.slice a b) (s.slice (a-w) (t+w)) C.length (s.grow a t e) :=
    ⟨H.1,fun i hi ↦ ⟨(H.2 i hi).1,fun x hx y hy ↦
      (H.2 i hi).2 x hx y (s.slice_sub a b hy)⟩⟩
  obtain ⟨P,Q,_,_,x,z,f,p₁,p₂⟩ := v.split_neutral sep y c
  refine ⟨value P,value Q,⟨_,x.enlarge (Finset.coe_subset.mpr (H.1 _ le_rfl)),p₁,rfl⟩,
    ⟨_,z.enlarge (Finset.coe_subset.mpr ?_),p₂,rfl⟩,f⟩
  intro i hi
  obtain ⟨m,a⟩ := Finset.mem_sdiff.mp hi
  rw [← s.slice_split lt gt,Finset.mem_union] at m
  exact m.resolve_left (by simpa [CircleNet.grow] using a)

theorem NeutralOn.sectors (q : NeutralOn p K n (d.belt D m) 0 r u)
    (sep : Separated n) (c : Cell) (hd : D.Large m) (room : 8*r*r ≤ m)
    (a : 0 ≤ t) (b : t ≤ A.length) (y : A.length ≤ D.circumference) :
    ∃ Q P H, NeutralOn p K n (d.sector D m (A.outside D)) 0 r Q ∧
      NeutralOn p K n (d.sector D m (A.first t)) 0 r P ∧
      NeutralOn p K n (d.sector D m (A.last t)) 0 r H ∧ u = Q*(P*H) := by
  let s := d.circle c hd
  let l := A.start+A.length-s.period
  have h : (r:ℝ)*(8*r) ≤ (m:ℝ) := by rw [mul_comm (r:ℝ)]; exact_mod_cast room
  have z : NeutralOn p K n (s.slice l (A.start+A.length)) 0 r u := by
    rw [show A.start+A.length = l+s.period from (sub_add_cancel ..).symm,s.slice_start]
    exact q
  have t₀ : l ≤ A.start := by unfold l; change A.start + A.length - D.circumference ≤ _; linarith
  obtain ⟨Q,R,hQ,hR,p₀⟩ := z.split sep (d.circle_step c hd r) (by positivity) h t₀ (by linarith)
  obtain ⟨P,H,hP,hH,p₁⟩ := hR.split sep (d.circle_step c hd r) (by positivity) h
    (le_add_of_nonneg_right a) (add_le_add_right b A.start)
  refine ⟨Q,P,H,?_,?_,?_,by rw [p₀,p₁]⟩
  · rw [← s.slice_shift,show l-(m:ℝ)+s.period = A.start+A.length-m by unfold l; ring,
      show A.start+(m:ℝ)+s.period = A.start+s.period+m by ring] at hQ
    exact (d.outside_slice c hd A) ▸ hQ
  · rw [sector,← d.circle_expanded c hd]
    exact hP
  rw [sector,← d.circle_expanded c hd]
  exact hH.enlarge (s.slice_mono (by simp [Arc.last]) (by simp only [Arc.last]; linarith))

end Onsiteability
