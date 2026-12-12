import Onsiteability.FaceRegister

/-! # An actual joint label resolution with nonzero columns for every assignment -/

noncomputable section
namespace Onsiteability.Face

variable {G B I : Type} [Group G] [Group B] [Fintype B] [Fintype I]
  {e : Extension G B} {L : ℕ}

structure Letters (e : Extension G B) (L : ℕ) (I : Type) [Fintype I] where
  site : Site → G →* U
  action : G →* U
  single : ∀ x, Resolution (register B x) B
  joint : Resolution ((torus L).sup (register B)) I
  read : I → Site → B
  onsite : ∀ x, Onsite e (register B x) (site x) ∧ Reference e (register B x) (site x)
  move : ∀ x g b, conjugate (site x g) ((single x).P b) = (single x).P (e.rightHom g * b)
  genuine : Onsite e ((torus L).sup (register B)) action
  product : ∀ g, action g = onsiteProduct (torus L).toList site g
  projects : ∀ i x, x ∈ torus L → (single x).P (read i x) * joint.P i = joint.P i
  select : ∀ (b : Site → B) (X : Op), (∀ i ∈ torus L, (single i).P (b i) * X = X) →
    ∃ j, (∀ i ∈ torus L, read j i = b i) ∧ joint.P j * X = X

theorem letters (s : Section e) (he : Central e) (L : ℕ) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (Letters e L I) := by
  choose v q u r m using register_rep s he
  have g := (register_geo B).separated
  obtain ⟨W,w,y⟩ := assemble_finset (S := torus L) (fun i _ j _ ↦ g i j) (fun i _ ↦ u i)
  obtain ⟨J,inst,p,read,h,t⟩ := joint_readout q (torus L) g
  exact ⟨J,inst,⟨⟨v,W,q,p,read,fun x ↦ ⟨u x,r x⟩,m,w,y,h,t⟩⟩⟩

namespace Letters
variable (p : Letters e L I)

theorem transport (i : I) (g : Site → G) :
    let w := Parallel.over (torus L) fun j ↦ p.site j (g j)
    ∃ k, (∀ j ∈ torus L, p.read k j = e.rightHom (g j) * p.read i j) ∧
      p.joint.P k * (w.val * p.joint.P i) = w.val * p.joint.P i := by
  intro w
  apply p.select (fun j ↦ e.rightHom (g j) * p.read i j)
  intro j hj
  have a : Cut.AgreesOn w (p.site j (g j)) (register B j) :=
    Parallel.on_one (fun _ _ _ _ d ↦ (register_geo B).separated _ _ d)
      (u := fun k ↦ p.site k (g k)) (fun k _ ↦ (p.onsite k).1.1 _) hj
  apply Pack.push_label (p.projects i j hj)
  rw [a _ ((p.single j).mem _),p.move]

theorem shift_label (i : I) (g : G) :
    ∃ k, (∀ j ∈ torus L, p.read k j = e.rightHom g * p.read i j) ∧
      p.joint.P k * ((p.action g).val * p.joint.P i) = (p.action g).val * p.joint.P i := by
  rw [p.product]
  exact p.transport i (fun _ ↦ g)

theorem full (s : Section e) (b : Site → B) :
    ∃ i, (∀ j ∈ torus L, p.read i j = b j) ∧ p.joint.P i ≠ 0 := by
  have m : ∃ i, p.joint.P i ≠ 0 := by
    let _ := hilbert_nontrivial
    by_contra! z
    have a := p.joint.total
    simp [z] at a
  obtain ⟨i,hi⟩ := m
  let g := fun j ↦ lift s (b j * (p.read i j)⁻¹)
  obtain ⟨k,u,t⟩ := p.transport i g
  refine ⟨k,fun j hj ↦ ?_,fun z ↦ ?_⟩
  · rw [u j hj]
    simp [g]
  · rw [z,zero_mul] at t
    exact unitary_mul_ne hi _ t.symm

theorem distinguish (i k : I) {j : Site} (m : j ∈ torus L) (d : p.read i j ≠ p.read k j) :
    ∃ Z ∈ localAlg (register B j), IsEven Z ∧ p.joint.P i * Z = p.joint.P i ∧
      Z * p.joint.P k = 0 := by
  refine ⟨(p.single j).P (p.read i j),(p.single j).mem _,(p.single j).even _,?_,?_⟩
  · have h := congrArg star (p.projects i j m)
    rwa [star_mul,p.joint.adj,(p.single j).adj] at h
  conv_lhs => rhs; rw [← p.projects k j m]
  rw [← mul_assoc,(p.single j).orthogonal _ _ d,zero_mul]

end Letters
end Onsiteability.Face
