import Onsiteability.TorusMove

/-!
# Covariance of the actual input, retaining its phase

A cell translation permutes the copies of each layer. Only gates of
that same valid layer are reordered. Formula substitution preserves
the order of the CAR generators even at the periodic seam.
-/

noncomputable section
namespace Onsiteability.Relabel

variable {c : Cell} {d : Device} {z : Site} {L : ℕ} {u : U}
  (p : 0 < L) (dvd : c.q ∣ L) (h : Transports c d L (shift c.q z) u)

include p dvd h in
theorem Transports.formula {A : Finset Site} {a : Formula} (ha : a.Fits c A) (x : Site) :
    conjugate u (a.eval (move L (shift c.q x))) =
      a.eval (move L (shift c.q (move (L/c.q) z x))) := by
  have v (i : Site) : Moves u (c.device i) 0 (move L (shift c.q x) i)
      (move L (shift c.q (move (L/c.q) z x)) i) := by
    have t := (h.2 _ (member p (shift c.q x) i)).1
    rw [cell_at dvd,add,← shift_add] at t
    unfold move at *
    exact (show Moves u (c.device i) 0 _ _ from by
      rw [show wrap L (i + shift c.q (wrap (L/c.q) (x+z))) =
        wrap L (i+shift c.q (x+z)) from shift_wrap dvd i (x+z)]
      exact t)
  induction a with
  | scalar m => exact (conjugate u).toAlgEquiv.commutes m
  | creator i j => exact (v i).creator ha.2
  | matrix i n j k =>
    have e : n = (c.device i).levels := ha.2
    subst n
    exact (v i).matrix j k
  | plus a b ia ib => rw [Formula.eval,Formula.eval,map_add,ia ha.1,ib ha.2]
  | times a b ia ib => rw [Formula.eval,Formula.eval,map_mul,ia ha.1,ib ha.2]
  | adjoint a ia => rw [Formula.eval,Formula.eval,map_star,ia ha]

def copies (L : ℕ) (l : List (Pattern c)) (x : Site) :=
  l.map fun p ↦ p.formula.eval (move L (shift c.q x))

def layer (L : ℕ) (l : List (Pattern c)) :=
  (torus (L/c.q)).toList.flatMap (copies L l)

theorem orbit_entries {r : Rule c} {C : Circuit} (he : raw C = instantiate L r) :
    entries C = r.map (layer L) := by
  have a : entries C = (raw C).map (List.map Prod.snd) := by
    rw [entries,raw,List.map_map]
    apply List.map_congr_left
    intro l _
    simp only [Function.comp_apply,List.map_map]
    rfl
  rw [a,he,instantiate,List.map_map]
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_apply,List.map_flatMap,List.map_map]
  rfl

include p dvd h

theorem Transports.layer_perm (l : List (Pattern c)) :
    ((layer L l).map (conjugate u)).Perm (layer L l) := by
  have e : 0 < L/c.q := Nat.div_pos (Nat.le_of_dvd p dvd) c.positive
  have b (i : Site) : (copies L l i).map (conjugate u) =
      copies L l (move (L/c.q) z i) := by
    rw [copies,copies,List.map_map]
    exact List.map_congr_left fun a _ ↦ h.formula p dvd a.fits i
  have t := (order e z).flatMap_right (copies L l)
  rw [List.flatMap_map] at t
  simp only [layer,List.map_flatMap,b]
  exact t

theorem Transports.covariant {r : Rule c} {C : Circuit} {k : ℕ}
    (hv : ValidCircuit c.net (torus L) L k C) (he : raw C = instantiate L r) :
    act u (value C) = value C := by
  apply Subtype.ext
  rw [act_val,entries_value,orbit_entries he,map_list_prod,List.map_map,List.map_map,List.map_map]
  apply congrArg List.prod
  refine List.map_congr_left fun l hl ↦ ?_
  change conjugate u (layer L l).prod = (layer L l).prod
  rw [map_list_prod]
  symm
  apply (h.layer_perm p dvd l).symm.prod_eq'
  apply entries_commute c.separated hv
  rw [orbit_entries he]
  exact List.mem_map.mpr ⟨l,hl,rfl⟩

end Onsiteability.Relabel
