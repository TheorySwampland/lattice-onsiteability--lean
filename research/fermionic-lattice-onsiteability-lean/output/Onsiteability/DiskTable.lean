import Onsiteability.PlainPrimitive
import Onsiteability.OuterChoice
import Onsiteability.Truncation
import Onsiteability.BoundaryAssembly

/-!
# The finite positive table of equation (6) directly from the first disk tests

Only the ordinary physical cutoffs occur in the final formula. The
threshold for the torus can depend on the disk. The table works for
all compatible tori beyond that threshold and for every angular cut.
-/

noncomputable section
namespace Onsiteability
open CommonDevice

variable {G B : Type} [Group G] [Group B] {e : Extension G B} {f : Family G} {s : Section e}

def DiskTable (s : Section e) (f : Family G) : Prop :=
  ∃ k m : ℕ, margin k ≤ m ∧ ∀ R ≥ m+16*(m*m), ∀ D : Disk, ∀ hd : D.Large R,
    let n := (plainCut D).circle f.cell hd
    let w := buffer R/10
    ∃ N, (∀ L, Compatible f.cell.q N L → FitsDisk D L k ∧
      (∀ g, ValidCircuit f.cell.net (D.sites 0) 0 (margin k) (f.truncated s L (D.sites 0) g)) ∧
      (f.plain s L D).Agrees D (margin k) f s ∧
      (∀ M, Compatible f.cell.q N M → f.theta s L (D.sites 0) = f.theta s M (D.sites 0)) ∧
      ∀ g h, LocalEven n.whole (f.theta s L (D.sites 0) g h) ∧
        n.Range (f.theta s L (D.sites 0) g h) w) ∧
    ∃! ρ : B → ℚ, (∀ g, 0 < ρ g) ∧ ρ 1 = 1 ∧ (∀ g, IndexSquare (ρ g)) ∧
      ∀ L, Compatible f.cell.q N L → ∀ g h t,
        ρ g * ρ h * n.flow (f.theta s L (D.sites 0) g h) w t = ρ (g*h)

variable [Finite B]

theorem Admissible.disk_table (h : Admissible e f) (he : Central e)
    (input : ∃ r : ℕ, ∀ D : Disk, D.Large r → ∃ a : Restriction B,
      a.Agrees D r f s ∧ After.Initial a D r f s) : DiskTable s f := by
  obtain ⟨t,H⟩ := input
  obtain ⟨k,P⟩ := h.stable_reference s
  let r := max (margin k) (regularBound B t)
  have x : margin k ≤ r := le_max_left _ _
  have y : regularBound B t ≤ r := le_max_right _ _
  have t' : t ≤ r := (Nat.le_add_right t 6).trans ((regularBound_spec B t).1.trans y)
  let M := outerBound r (Nat.card B)
  have v : r ≤ M := outer_le le_rfl
  obtain ⟨m,l,Q⟩ := h.physical_cut s M
  have km := (x.trans v).trans l
  refine ⟨k,m,km,fun R hR D hd ↦ ?_⟩
  have dM := hd.lower (show M ≤ R by omega)
  have dr := dM.lower v
  obtain ⟨a,ha,hi⟩ := H D (dr.lower t')
  obtain ⟨_,_,_,_,_,_,_,_,_,aa,bb,_⟩ := Restriction.assemble_boundary he dr y ha hi
  obtain ⟨p,h₀,c₀,_⟩ := Restriction.outer_choice he h dM le_rfl aa bb
  obtain ⟨W,hW⟩ := Q D (outerCut D r (Nat.card B)) h₀.1
  obtain ⟨N,U⟩ := P D
  obtain ⟨L,hL⟩ := compatible_large f.cell.positive N
  obtain ⟨_,_,hv,stable⟩ := U L hL
  obtain ⟨b,eb,hb,z⟩ := Restriction.pack_plain he h hv rfl x (le_refl M)
  have eq := z.trans (f.plain_defect s L D (margin k))
  have prop (g j : B) :
      Bidirectional f.cell.net (D.sites 0) (3*(m*m)) (f.theta s L (D.sites 0) g j) := by
    rw [← f.plain_defect s L D (margin k)]
    exact (Restriction.plain_range hv rfl _ _).widen (by gcongr)
  obtain ⟨bounds,ρ,pos,one,shape,_,law⟩ := Restriction.plain_primitive hd l hR
    h₀ c₀ (D.plain_inside r) hb eb eq prop hW
  refine ⟨N,fun V hV ↦ ?_,ρ,⟨pos,one,shape,?_⟩,fun q hq ↦ ?_⟩
  · obtain ⟨fit,gate,agree,e⟩ := U V hV
    exact ⟨fit,gate,agree,e,by rw [← stable V hV]; exact bounds⟩
  · intro V hV
    rw [← stable V hV]
    exact law
  · let n := (plainCut D).circle f.cell hd
    let j := fun g k ↦ n.flow (f.theta s L (D.sites 0) g k) (buffer R/10) 0
    exact positive_primitive_unique (j := j) hq.1 pos
      (fun g k ↦ hq.2.2.2 L hL g k 0) (fun g k ↦ law g k 0)

theorem Vanishing.disk_table (v : Vanishing s f) (he : Central e) (h : Admissible e f) :
    DiskTable s f := by
  obtain ⟨r,_,H⟩ := v
  apply h.disk_table he
  refine ⟨r,fun D hd ↦ ?_⟩
  obtain ⟨a,ha,b,_⟩ := H D hd
  refine ⟨a,ha,fun g k ↦ ?_⟩
  obtain ⟨one,c,eq⟩ := b g k
  exact ⟨eq ▸ c.local_value,one⟩

end Onsiteability
