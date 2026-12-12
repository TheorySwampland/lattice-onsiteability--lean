import Onsiteability.BlockLayer

/-! # The last parity equation and exact phase on a ring -/

noncomputable section
namespace Onsiteability.Cut

variable {n : Site → Region} {L r : ℕ} {a : Block} {l : List Block} {u v : U}

theorem total_parity (p : Path n L r l) (hn : Separated n) (m : Matches n l v u) :
    conjugate u (regionParity ((sites l).sup n)).val =
      conjugate v (regionParity ((sites l).sup n)).val := by
  induction l with
  | nil =>
    rw [sites,Finset.sup_empty,parity_bosonic (R := ⊥) rfl]
    exact (map_one (conjugate u)).trans (map_one (conjugate v)).symm
  | cons a l ih =>
    have d : Disjoint (a.sup n) ((sites l).sup n) := Prod.disjoint_iff.mpr (hn.on_sets p.split)
    rw [sites,Finset.sup_union,regionParity_sup d]
    have e := ih p.tail (fun c hc ↦ m c (List.mem_cons_of_mem _ hc))
    change conjugate u ((regionParity (a.sup n)).val * (regionParity ((sites l).sup n)).val) =
      conjugate v ((regionParity (a.sup n)).val * (regionParity ((sites l).sup n)).val)
    rw [map_mul,map_mul,m a List.mem_cons_self,e]

theorem close_parity (p : Path n L r (a::l)) (hn : Separated n)
    (hu : LocalEven ((sites (a::l)).sup n) u) (hv : LocalEven ((sites (a::l)).sup n) v)
    (m : Matches n l v u) : Matches n (a::l) v u := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hc
  · have e := total_parity p.tail hn m
    have f := (ad_fixed (commute_val hu.commutes_parity).symm).trans
      (ad_fixed (commute_val hv.commutes_parity).symm).symm
    have d := Prod.disjoint_iff.mpr (hn.on_sets p.split)
    rw [sites,Finset.sup_union,regionParity_sup d] at f
    let Y := (regionParity ((sites l).sup n)).val
    change conjugate u ((regionParity (c.sup n)).val * Y) =
      conjugate v ((regionParity (c.sup n)).val * Y) at f
    have z : Y * star Y = 1 := (regionParity _).property.2
    have e' : conjugate u Y = conjugate v Y := e
    rw [map_mul,map_mul,e'] at f
    have g := congrArg (· * conjugate v (star Y)) f
    rw [mul_assoc,mul_assoc,← map_mul,z,map_one,mul_one,mul_one] at g
    exact g
  · exact m c hc

theorem Path.phase (p : Path n L r (a::l)) {g : Layer}
    (hg : ValidLayer n (sites (a::l)) L r g) (z : Phase) :
    ∃ g', ValidLayer n (sites (a::l)) L r g' ∧ layerValue g' = Onsiteability.phase z * layerValue g := by
  cases g with
  | nil =>
    let k : Gate := ⟨a,Onsiteability.phase z⟩
    have e : k.Valid n (sites (a::l)) L r :=
      ⟨p.nonempty List.mem_cons_self,Finset.coe_subset.mpr (mem_sites List.mem_cons_self),
        p.size _ List.mem_cons_self,phase_local _ _⟩
    exact ⟨[k],by simpa [ValidLayer] using e,rfl⟩
  | cons x xs =>
    let k : Gate := ⟨x.support,Onsiteability.phase z * x.op⟩
    obtain ⟨d,h⟩ := hg
    obtain ⟨ne,t,b,v⟩ := h x List.mem_cons_self
    have e : k.Valid n (sites (a::l)) L r :=
      ⟨ne,t,b,(phase_local _ _).mul v⟩
    refine ⟨k::xs,⟨List.pairwise_cons.mpr (List.pairwise_cons.mp d),fun y hy ↦ ?_⟩,?_⟩
    · rcases List.mem_cons.mp hy with rfl|hy
      · exact e
      · exact h y (List.mem_cons_of_mem _ hy)
    · exact mul_assoc (Onsiteability.phase z) x.op (layerValue xs)

end Onsiteability.Cut
