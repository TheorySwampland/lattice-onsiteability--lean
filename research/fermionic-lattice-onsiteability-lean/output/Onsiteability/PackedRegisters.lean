import Onsiteability.BundledLabel

/-! # The actual stabilizing product and target action in the device coordinates -/

noncomputable section
namespace Onsiteability.Face
open Plaquette Density
open scoped Classical

variable {G B I : Type} [Group G] [Group B] [Fintype B] [Fintype I]
  {e : Extension G B} {s : Section e} {L D : ℕ} {f : Family G} {c : Cell}
  {w : U} {p : Letters e L I} {T : G → U}
variable {A : G → U} {n : Site → Region} {l : ∀ i, Resolution (n i) B}

theorem Copies.move (h : Copies p w l)
    (ht : ∀ g, LocalEven ((torus L).sup (balanced c D B)) (T g))
    (g : G) (i : Site) (hi : i ∈ torus L) (x : B) :
    conjugate (act w (T g * p.action g)) ((l i).P x) = (l i).P (e.rightHom g*x) := by
  rw [h i hi,h i hi,conjugate_act,← conjugate_mul w⁻¹ w,inv_mul_cancel,conjugate_one,
    p.target_move ht g i hi]

theorem Packing.products (h : Packing f.cell D B L w)
    (z : Products e f D L (fun g ↦ A g * p.action g) (fun g ↦ T g * p.action g))
    (ha : ∀ g, LocalEven ((torus L).sup f.cell.net) (f.op L g))
    (ht : ∀ g, LocalEven ((torus L).sup (balanced f.cell D B)) (T g)) :
    let b := bundled L D B
    ∃ (v u : Site → G →* U) (l : ∀ i, Resolution (b.net f.cell i) B),
      Based e b.anchor b.auxiliary v ∧ Copies p w l ∧
      Registers e (b.net f.cell) (torus L) l u (fun g ↦ act w (T g * p.action g)) ∧
      ∀ g, f.op L g * b.product v g = act w (A g * p.action g) := by
  obtain ⟨v,u,d,t,i,o⟩ := z
  obtain ⟨l,m⟩ := h.copies p
  refine ⟨Pack.turn w v,Pack.turn w u,l,fun x hx ↦
    ⟨(h.aux x hx).onsite (d x hx).1,(h.aux x hx).reference (d x hx).2⟩,m,
    ⟨((bundled L D B).net_geometric f.cell).separated,fun x hx ↦
      (h.full x hx).onsite (t x hx).1,fun g ↦ ?_,m.move ht⟩,fun g ↦ ?_⟩
  · exact (congrArg (act w) (o g)).trans (Bundle.turned L D (Nat.card B) w u g).symm
  have q : act w (f.op L g) = f.op L g := Subtype.ext (h.fixes _ (ha g).1)
  have t₀ : A g * p.action g = stabilized f L v g := i g
  rw [t₀,stabilized,act_mul,q,bundled,Bundle.turned]

omit [Group B] [Fintype B] in
theorem Packing.change (h : Packing c D B L w) {j : ℕ} {C : Circuit}
    (v : ValidCircuit (recorded c D B) (torus L) L j C) :
    ValidCircuit ((bundled L D B).net c) (torus L) L j (recodeCircuit w C) :=
  v.change_slots h.even (fun i hi ↦ (h.full i hi).2.1)

theorem packed_input (w : U) {C : Circuit} {u a : U} (t : a = act w u) :
    act (value (recodeCircuit w (adjCircuit C))) a =
      act w ((value C)⁻¹ * u * value C) := by
  rw [recode_value,adjCircuit_value,t,act_act]
  simp only [act]
  group

end Onsiteability.Face
