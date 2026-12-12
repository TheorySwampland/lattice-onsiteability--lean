import Onsiteability.IndexTensor
import Onsiteability.Restriction
import Onsiteability.Padding

/-!
# Exact propagation under disjoint onsite additions

The net inclusion is literal. In particular an existing register is not
silently replaced by a larger qudit or counted twice. The added unitary is
assembled from independent genuine onsite factors.
-/

noncomputable section
namespace Onsiteability

variable {n t : Site → Region} {A : Finset Site} {w : ℕ} {u v : U}

/-- Local output in any finite set of registers above the given sites. -/
def NearOutput (p : Site → Prop) (X : Op) : Prop :=
  ∃ R : Region, Located p R ∧ X ∈ localAlg R

theorem NearOutput.adjoin {p : Site → Prop} {S : Set Op}
    (h : ∀ X ∈ S, NearOutput p (conjugate u X))
    {X : Op} (hx : X ∈ StarAlgebra.adjoin ℂ S) :
    NearOutput p (conjugate u X) := by
  induction hx using StarAlgebra.adjoin_induction with
  | mem _ hx => exact h _ hx
  | algebraMap z =>
    rw [show conjugate u (algebraMap ℂ Op z) = algebraMap ℂ Op z from
      (conjugate u).toAlgEquiv.commutes z]
    exact ⟨⊥,located_bot _,(localAlg _).algebraMap_mem z⟩
  | add X Y _ _ hx hy =>
    obtain ⟨B,hb,hx⟩ := hx
    obtain ⟨C,hc,hy⟩ := hy
    rw [map_add]
    exact ⟨_,hb.sup hc,add_mem (localAlg_mono le_sup_left hx) (localAlg_mono le_sup_right hy)⟩
  | mul X Y _ _ hx hy =>
    obtain ⟨B,hb,hx⟩ := hx
    obtain ⟨C,hc,hy⟩ := hy
    rw [map_mul]
    exact ⟨_,hb.sup hc,mul_mem (localAlg_mono le_sup_left hx) (localAlg_mono le_sup_right hy)⟩
  | star _ _ hx =>
    obtain ⟨B,hb,hx⟩ := hx
    rw [map_star]
    exact ⟨_,hb,star_mem hx⟩

theorem from_union {R S : Region} {X : Op} (h : X ∈ generator (R ⊔ S)) :
    X ∈ localAlg R ∨ X ∈ localAlg S := by
  rcases h with ⟨y,hy,rfl⟩ | ⟨y,hy,a,b,rfl⟩
  · exact (Finset.mem_union.mp hy).imp create_mem create_mem
  · exact (Finset.mem_union.mp hy).imp (fun h ↦ spin_mem h a b) (fun h ↦ spin_mem h a b)

theorem Spreads.tensor (hd : Disjoint (A.sup n) (A.sup t))
    (hu : LocalEven (A.sup n) u) (hv : LocalEven (A.sup t) v)
    (hs : Spreads n A w u) (hs' : Spreads t A w v) : Spreads (n ⊔ t) A w (u*v) := by
  intro x hx X hX
  refine NearOutput.adjoin (u := u*v) ?_ hX
  intro Y hY
  rcases from_union hY with h | h
  · rw [conjugate_mul,hv.fixes (Prod.disjoint_iff.mp hd.symm) (localAlg_mono (Finset.le_sup hx) h)]
    exact hs _ hx _ h
  · rw [(hu.commute hv (Prod.disjoint_iff.mp hd)).eq,conjugate_mul,
      hu.fixes (Prod.disjoint_iff.mp hd) (localAlg_mono (Finset.le_sup hx) h)]
    exact hs' _ hx _ h

theorem DiskQCA.tensor (hd : Disjoint (A.sup n) (A.sup t))
    (hu : DiskQCA n A w u) (hv : DiskQCA t A w v) : DiskQCA (n ⊔ t) A w (u*v) := by
  have hn := hu.1.localEven
  have ht := hv.1.localEven
  refine ⟨?_, Spreads.tensor hd hn ht hu.2.1 hv.2.1, ?_⟩
  · rw [Finset.sup_sup]
    exact ((hn.mono le_sup_left).mul (ht.mono le_sup_right)).supported
  · rw [(hn.commute ht (Prod.disjoint_iff.mp hd)).eq,mul_inv_rev]
    exact Spreads.tensor hd hn.inv ht.inv hu.2.2 hv.2.2

theorem ValidCircuit.grow {m : Site → Region} (hn : ∀ i ∈ A, n i ≤ m i)
    {C : Circuit} {L : ℕ} (hc : ValidCircuit n A L w C) : ValidCircuit m A L w C := by
  refine ⟨hc.1,fun l hl ↦ ⟨(hc.2 _ hl).1,fun g hg ↦ ?_⟩⟩
  obtain ⟨h1,h2,h3,h4⟩ := (hc.2 _ hl).2 g hg
  exact ⟨h1,h2,h3,h4.mono (Finset.sup_mono_fun fun i hi ↦ hn i (h2 hi))⟩

variable {G B : Type} [Group G] [Group B] {e : Extension G B}

theorem onsiteProduct_site {l : List Site} {v : Site → G →* U}
    (hs : Separated t) (hv : ∀ i ∈ l, Onsite e (t i) (v i))
    (g : G) (x : Site) {X : Op} (hx : X ∈ localAlg (t x)) :
    conjugate (onsiteProduct l v g) X ∈ localAlg (t x) := by
  induction l with
  | nil => rw [show onsiteProduct [] v g = 1 from rfl,conjugate_one]; exact hx
  | cons i l ih =>
    have h := ih fun j hj ↦ hv j (List.mem_cons_of_mem i hj)
    have hi := (hv i (List.mem_cons_self ..)).1 g
    change conjugate (v i g * onsiteProduct l v g) X ∈ _
    rw [conjugate_mul]
    by_cases he : i = x
    · subst i
      exact hi.ad_mem h
    · rw [hi.fixes (Prod.disjoint_iff.mp (hs _ _ he)) h]
      exact h

/-- Assembly retains a spread of zero on the extra registers. -/
theorem onsite_product_disk (ht : Geometric t) {v : Site → G →* U}
    (hv : ∀ i ∈ A, Onsite e (t i) (v i)) (w : ℕ) :
    ∃ V : G →* U, Onsite e (A.sup t) V ∧
      (∀ g, V g = onsiteProduct A.toList v g) ∧ ∀ g, DiskQCA t A w (V g) := by
  obtain ⟨V,hV,he⟩ := assemble_finset (fun i _ j _ ↦ ht.separated i j) hv
  have hsp (g : G) : Spreads t A (w*w) (V g) := by
    intro x _ X hx
    have hl : Located (close (w*w) x) (t x) := by
      refine ⟨fun y hy ↦ ?_,fun y hy ↦ ?_⟩
      · rw [(ht x).1 y hy]; simp [close]
      · rw [(ht x).2 y hy]; simp [close]
    rw [he]
    exact ⟨t x,hl,onsiteProduct_site ht.separated (fun _ h ↦ hv _ (Finset.mem_toList.mp h)) _ _ hx⟩
  exact ⟨V,hV,he,fun g ↦ ⟨(hV.1 g).supported,hsp g, (map_inv V g) ▸ hsp g⁻¹⟩⟩

end Onsiteability
