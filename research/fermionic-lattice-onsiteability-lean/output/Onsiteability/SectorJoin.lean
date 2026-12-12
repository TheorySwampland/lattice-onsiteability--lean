import Onsiteability.ImplementedArc

/-! # Absorbing a neutral remainder into the three graded edge words -/

noncomputable section
namespace Onsiteability
open Cut Density.Texture
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J] {R : Region} {p : Resolution R I}
  {K : J → Region} {D : Disk} {A : Arc} {d : Cut} {s : CircleNet} {n : Site → Region}
  {L r m j k : ℕ} {a b t e w : ℝ} {u v z : U}
variable {O Q P H : U} {f g h : I → J → F₂} {i : ℕ}

def joinCost (r k : ℕ) := (k+k+r+(k+k))+k

theorem NeutralOn.join_sectors
    (x : NeutralOn p K n (d.belt D m) 0 r (O * (Q * (P * H))⁻¹))
    (c : Cell) (sep : Separated n) (hd : D.Large i) (room : m+8*((k+k)*(k+k)) ≤ i)
    (depth : 8*r*r ≤ m) (l : 0 ≤ t) (y : t ≤ A.length) (z : A.length ≤ D.circumference)
    (mq : Implemented n (d.sector D m (A.outside D)) 0 k Q)
    (mp : Implemented n (d.sector D m (A.first t)) 0 k P)
    (mh : Implemented n (d.sector D m (A.last t)) 0 k H)
    (gq : Profile p K Q f) (gp : Profile p K P g) (gh : Profile p K H h) :
    ∃ q v w, Implemented n (d.sector D i (A.outside D)) 0 (joinCost r k) q ∧
      Implemented n (d.sector D i (A.first t)) 0 (joinCost r k) v ∧
      Implemented n (d.sector D i (A.last t)) 0 (joinCost r k) w ∧
      O = q * (v*w) ∧ Profile p K (v*w) (g+h) := by
  have le : m ≤ i := by omega
  obtain ⟨q₀,p₀,h₀,q₁,p₁,h₁,a⟩ := x.sectors sep c (hd.lower le) depth l y z
  have q₂ := mq.on_set (show d.sector D m (A.outside D) ⊆ d.inside from Finset.inter_subset_left)
  have p₂ := mp.on_set (show d.sector D m (A.first t) ⊆ d.inside from Finset.inter_subset_left)
  have g₀ := gq
  obtain ⟨_,r₀⟩ := g₀
  have ep : Profile p K p₀ 0 := by
    obtain ⟨_,_,vp,rfl⟩ := p₁
    exact vp.product r₀.sep
  have eh : Profile p K h₀ 0 := by
    obtain ⟨_,_,vh,rfl⟩ := h₁
    exact vh.product r₀.sep
  refine ⟨q₀*Q,act Q⁻¹ p₀ * P,act (Q*P)⁻¹ h₀ * H,?_,?_,?_,?_,?_⟩
  · exact ((q₁.implemented.mul mq).on_set (Cut.sector_grow c hd le)).widen (by unfold joinCost; omega)
  · exact (p₁.implemented.shift_sector (q₂.widen (by omega : k ≤ k+k)) c sep hd room).mul
      (mp.on_set (Cut.sector_grow c hd le))
  · exact (h₁.implemented.shift_sector (q₂.mul p₂) c sep hd room).mul
      (mh.on_set (Cut.sector_grow c hd le))
  · rw [mul_inv_eq_iff_eq_mul.mp a]
    simp only [act]
    group
  · have f₁ := (ep.by_action gq.inv).mul gp
    have f₂ := (eh.by_action (gq.mul gp).inv).mul gh
    rw [zero_add g] at f₁
    rw [zero_add h] at f₂
    exact f₁.mul f₂

end Onsiteability
