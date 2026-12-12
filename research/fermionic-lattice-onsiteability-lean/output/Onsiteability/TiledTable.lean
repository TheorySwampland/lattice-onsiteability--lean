import Onsiteability.TranslatedFace
import Onsiteability.FaceTable

/-!
# Uniform translated square table on the actual grid

The device, frame thickness, interior loss and propagation bounds precede
the side of a face. The prototype precedes the number of faces. Its
coordinate changes act on both the lifts and the two site representations.
-/

noncomputable section
namespace Onsiteability
open Face Tangent

variable {G B : Type} [Group G] [Group B] {e : Extension G B}
  {f : Family G} {s : Section e}

theorem Face.full_kernel (s : Section e) (R : Region) (D : B → U) (g : G) :
    full s R D (parity e * g) = regionParity R * full s R D g := by
  conv => lhs; rw [decompose s g,← mul_assoc]
  change full s R D (e.inl odd * e.inl _ * _) = _
  rw [← map_mul,at_coord,map_mul,mul_assoc]
  rfl

def Face.KernelLaw {N : ℕ} (e : Extension G B) (Y : Grid N → G → U) : Prop :=
  ∀ i g, Y i (parity e * g) = Y i (parity e) * Y i g

def TiledTable (e : Extension G B) (f : Family G) : Prop :=
  ∃ D j r k m J : ℕ, 0 < D ∧ ∀ n ≥ J, ∀ pn : 0 < n, f.cell.q ∣ 2*n →
    ∃ (v R : Site → G →* U) (X : G → U) (a : ℕ), ∀ N ≥ a, 0 < N →
      ∃ (F : G →* U) (W : Grid N → U) (v' R' : Site → G →* U),
        Onsite e ((torus (2*n*N)).sup f.cell.net) F ∧
        (∀ g, F g = f.op (2*n*N) g ∧ ValidCircuit f.cell.net (torus (2*n*N)) (2*n*N) m
          (f.volume (2*n*N) g)) ∧
        Tiling f.cell (Carrier.device D) n W ∧
        TileData e f D j r k pn v' R' (Face.copy W X) ∧ KernelLaw e (Face.copy W X) ∧
        ∀ i, ∀ y ∈ square n, v' (placeAt n i y) = (MulAut.conj (W i)).toMonoidHom.comp (v y) ∧
          R' (placeAt n i y) = (MulAut.conj (W i)).toMonoidHom.comp (R y)

theorem FaceTable.tiled_table (a : FaceTable s f) (h : Admissible e f) : TiledTable e f := by
  obtain ⟨D,m,r,k,J,d,_,_,_,v,R,hv,hr,T⟩ := a
  obtain ⟨M,b,H⟩ := h
  refine ⟨D,3+m*m,r,k,b,J,d,fun n hn pn q ↦ ?_⟩
  obtain ⟨_,_,X,u,_,_,_,_,o,z,x,read,L⟩ := T n hn pn
  refine ⟨v,R,X,max M u,fun N hN hp ↦ ?_⟩
  have p : 0 < 2*n*N := by positivity
  have dv : f.cell.q ∣ 2*n*N := dvd_mul_of_dvd_left q _
  have l : N ≤ 2*n*N := Nat.le_mul_of_pos_left _ (by positivity)
  obtain ⟨mh,uh⟩ := max_le_iff.mp (hN.trans l)
  obtain ⟨sub,_,formula,agree⟩ := L _ ⟨p,uh,dv⟩
  obtain ⟨c,t,i,y⟩ := H _ ⟨p,mh,dv⟩
  let F : G →* U := ⟨⟨f.op (2*n*N),i⟩,fun g k ↦ (t g k).symm⟩
  obtain ⟨W,w⟩ := tiling pn hp f.cell (Carrier.device D)
  obtain ⟨v',R',data,copy⟩ := w.realize pn hp q sub hv hr (w.covariant pn hp q c) o z x read agree
  refine ⟨F,W,v',R',⟨fun g ↦ (c g).2.local_value,y⟩,fun g ↦ ⟨rfl,(c g).2⟩,w,data,?_,copy⟩
  intro j g
  rw [Face.copy,Face.copy,Face.copy,z,formula,onSquare,full_kernel,act_mul]

theorem Vanishing.tiled_table [Finite B] (z : Vanishing s f) (he : Central e)
    (h : Admissible e f) : TiledTable e f := (z.face_table he h).tiled_table h

end Onsiteability
