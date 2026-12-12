import Onsiteability.PassageCancel

/-!
# Signed comparison of different lifts on a cut with spare slots

The two-cochain is the degree of the old relative quotient. Both
lifts are enlarged by the same action. Only the target interval
receives the compensating pair of endpoint Majoranas.
-/

noncomputable section
namespace Onsiteability
open OddEndpoint

variable {G B : Type} [Group G] [Group B] [Finite B] {e : Extension G B}
  {s : Section e} {f : Family G} {a b : Restriction B} {i t : IntervalChoice B}
  {D : Disk} {r : ℕ} {I : Arc} {C : B → Circuit} {A : Finset Site}

theorem IntervalChoice.compare_ready (he : Central e) (hd : D.Large (passageBound r))
    (hi : D.Long (passageBound r) I) (ec : b.cut = a.cut)
    (ha : a.Agrees D r f s) (ba : a.BoundaryValid D r f s)
    (hb : b.Agrees D r f s) (bb : b.BoundaryValid D r f s)
    (fi : i.Factors a D r I f.cell) (ei : i.EvenAssociators a D r I f.cell)
    (ft : t.Factors b D r I f.cell) (et : t.EvenAssociators b D r I f.cell)
    (si : i.split = I.length/2) (st : t.split = I.length/2)
    (hx : t.EndpointSupport b D r I f.cell) (room : OddEndpoint.Room t r)
    (vc : ∀ g, ValidCircuit (a.cut.net D r f.cell) (a.cut.belt D r) 0 r (C g))
    (change : ∀ g, b.disk g = value (C g) * a.disk g)
    (hs : A ⊆ a.cut.belt D r) (hu : ∀ z ∈ A, a.cut.pad z = none)
    (hr : 2 * Nat.card B ≤ r) (P : SlotPath a.cut D r I A t.split) :
    let p : Passage := ⟨D,I,a.cut,f.cell,r,hd,hi⟩
    ∃! χ : B → B → Bit, Closed χ ∧
      (∀ g k, EndDegree (p.region 30 p.a p.a) (p.difference a b i t C g k) (χ g k)) ∧
      ∃ z : B → B → B → Phase, ∀ g h k l, t.four b D r I g h k l =
        phase (d3 z g h k l) * (i.four a D r I g h k l * phase (correction s χ g h k l)) := by
  dsimp only
  obtain ⟨bd,bt,rfl⟩ : ∃ bd bt, b = (⟨a.cut,bd,bt⟩ : Restriction B) :=
    ⟨b.disk,b.boundary,by rw [← ec]⟩
  let b : Restriction B := ⟨a.cut,bd,bt⟩
  let p : Passage := ⟨D,I,a.cut,f.cell,r,hd,hi⟩
  have x : p.Reading s f a i := ⟨rfl,rfl,ha,ba,fi,ei,si⟩
  have y : p.Reading s f b t := ⟨rfl,rfl,hb,bb,ft,et,st⟩
  have h : p.Bridge a b C := ⟨vc,change⟩
  obtain ⟨χ,⟨hχ,deg⟩,uniq⟩ := h.relative_cocycle x y
  refine ⟨χ,⟨hχ,deg,?_⟩,fun v hv ↦ uniq v ⟨hv.1,hv.2.1⟩⟩
  obtain ⟨q,V,hp,hv,hq,ht⟩ := RegularNet.action s he f.cell ha.1 hs hu hr
  obtain ⟨j,sj,_,fj,ej,_,eq,_,phase_eq,_⟩ :=
    OddEndpoint.adjust (a := b) (i := t) s he hb bb hs q hp hv ht ft et hx room P hχ t.cochain
  obtain ⟨fa,ea,old⟩ := enlarged_phase ha fi ei q hv
  have x' : (p.larger q).Reading s f (a.enlarged s q V) i :=
    ⟨rfl,rfl,a.enlarged_agrees s q V ha hv hq,a.enlarged_boundary s q V ha ba hv,fa,ea,si⟩
  have y' : (p.larger q).Reading s f (b.enlarged s q V) j :=
    ⟨rfl,rfl,b.enlarged_agrees s q V hb hv hq,b.enlarged_boundary s q V hb bb hv,
      fj,ej,sj.trans st⟩
  have deg' := h.cancel_target (q := q) (V := V) (j := j) (χ := χ) x y deg hs hp hv P eq
  have h' : (p.larger q).Bridge (a.enlarged s q V) (b.enlarged s q V) C := h.grow q s V
  obtain ⟨z,hz⟩ := h'.even_phase x' y' deg'
  refine ⟨z,fun g u k l ↦ ?_⟩
  have v : j.four (b.enlarged s q V) D r I g u k l =
      phase (d3 z g u k l) * i.four (a.enlarged s q V) D r I g u k l := hz g u k l
  have w : j.four (b.enlarged s q V) D r I g u k l =
      t.four b D r I g u k l * phase (correction s χ g u k l) := phase_eq g u k l
  rw [w,old] at v
  rw [← mul_assoc,← v,mul_assoc,← map_mul,correction_two,map_one,mul_one]

end Onsiteability
