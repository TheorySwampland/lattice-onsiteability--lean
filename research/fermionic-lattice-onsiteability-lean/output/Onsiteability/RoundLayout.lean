import Onsiteability.RoundPole

/-! # The scalar layout with a fixed collar independent of the radius -/

noncomputable section
namespace Onsiteability.Plaquette.Round
open Density Real
open scoped Classical
variable {p N w b m r j : ℕ} {z x y i : Site} {D : Disk} {A : Arc} {u : Cut}
variable {q d k a : ℕ}

theorem layout (hp : 0 < q*d) (hn : 0 < N) (e : D = disk (q*d) N w)
    (room : q*d + (a+q*k) ≤ w) (h : D.Large (wide w)) (s : u.inside = D.sites 0) :
    Layout D u (eastArc D) (quarter D) (cells N) (-(N:ℤ)) (2*N+1) q d a k (wide w) := by
  have bw : a+q*k ≤ w := by omega
  obtain ⟨v,y,z⟩ := three e hp (by omega) bw h s
  refine ⟨cells_span N,?_,v,y,z,?_,?_⟩
  · intro i hi
    rw [FitsAnchor,s,e,← shift_mul]
    exact bulk hp bw hi
  · subst D
    rw [FitsAnchor,← shift_mul]
    intro x hx
    exact pole_cap h s (south_mark center hp hn) (pole_norm (Or.inl rfl) _)
      (close_grow room (close_add (south_offset _ _) (window_close hx)))
  · subst D
    rw [FitsAnchor,← shift_mul,show -(N:ℤ) + ((2*N+1:ℕ):ℤ) = N+1 by omega]
    intro x hx
    exact pole_cap h s (north_mark center hp hn) (pole_norm (Or.inr rfl) _)
      (close_grow room (close_add (north_offset _ _) (window_close hx)))

def reachBound (w j : ℕ) := wide w + 8*(j*j) + pad w + 2*(j*j) + 2*w

theorem geometry {n d k : ℕ} (pn : 0 < n) (pd : 0 < d) (hn : 0 < N)
    (e : D = disk (2*n*d*d) N w) (room : 2*n*d*d + scalarWidth n d k ≤ w)
    (bound : reachBound w j ≤ margin r) (large : D.Large (margin r)) :
    ScalarGeometry D (eastArc D) r j n d k := by
  unfold reachBound at bound
  obtain ⟨l,t⟩ := split_room large
  refine ⟨east_long large,by rw [e]; exact sites_nonempty ..,cells N,-(N:ℤ),2*N+1,
    wide w,quarter D,l,t,by omega,fun u s ↦ ?_,?_⟩
  · exact layout (by positivity) hn e room (large.lower (by omega)) s
  rw [e]
  exact covers (by positivity) (by omega) (by omega)

theorem trials {n d : ℕ} (pn : 0 < n) (pd : 0 < d) (j k : ℕ) :
    Face.RoundTrials j n d k := by
  let w := 2*n*d*d + scalarWidth n d k
  refine ⟨reachBound w j,fun r hr m hm ↦ ?_⟩
  obtain ⟨N,hN,h⟩ := disk_size (by positivity : 0 < 2*n*d*d) m w
  exact ⟨_,_,h,east_long h,geometry pn pd hN rfl le_rfl (hr.trans (by unfold margin; omega))
    (h.lower hm)⟩

end Onsiteability.Plaquette.Round
