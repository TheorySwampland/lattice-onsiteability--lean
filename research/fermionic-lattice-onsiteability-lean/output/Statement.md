# 96. Completeness of fermionic lattice onsiteability obstructions

[Atlas input](../input/atlas/source/entry.md) · [Original review](../input/atlas/review.toml) · [Source section](../input/manuscript/input/arxiv-2608.12455v3/source/draft.tex) · [Lean printout](../work/check/statement.log)

This is a review candidate for the periodic exact-unitary problem in Comparator `72201c4d`. It has no imported or local proof placeholder. All operator tests take place in one common representation, so that an identity here includes scalar phases unless the formula explicitly uses conjugation.

## Main

The declaration `Atlas96` records the disk-level convention. For the conservative timing discussed in the [updated supplement](../input/supplement/order.md), read [After.Claim false](Onsiteability/After.lean) for an unamplified original disk, or `After.Claim true` if ordinary bosons may already be present. These statements have the same periodic unitary hypotheses and conclusion. Their vanishing predicates differ, with implications recorded [below](#two-post-defect-conventions).

* **Claim.** For each finite central extension with kernel of order two, each normalized set-theoretic section and each admissible periodic family, the existence of compatible vanishing choices for the four successive tests is equivalent to uniform stable onsiteability.
* **Reading order.** Start with [Atlas96](Onsiteability/Definition.lean), then [Admissible](Onsiteability/Periodic.lean), [Vanishing](Onsiteability/Restriction.lean) and [StablyOnsite](Onsiteability/Stable.lean). The respective dependencies are [Extension](Onsiteability/Extension.lean), [Net](Onsiteability/Net.lean), [Boson](Onsiteability/Boson.lean), [Parity](Onsiteability/Parity.lean), [Circuit](Onsiteability/Circuit.lean), [Disk](Onsiteability/Disk.lean), [Index](Onsiteability/Index.lean), [Endpoint](Onsiteability/Endpoint.lean) and [Phase](Onsiteability/Phase.lean).
* **Deviation.** See the representation choices below. Several equivalences between concrete conventions and the literature are mathematical review obligations. The separate shared status has not been changed.

The printed target is

```lean
∀ (G B : Type) [Group G] [Group B] [Finite G] [Finite B] (e : Extension G B),
  Central e → ∀ (s : Section e) (F : Family G),
    Admissible e F → (Vanishing s F ↔ StablyOnsite e F)
```

The quantified section can be any normalized section. Its existence is proved. An extension is Mathlib's short exact sequence with kernel `Multiplicative (ZMod 2)`. Centrality is the stated condition on the image of the nonidentity bit. A section need not be a homomorphism. The identity `lift_mul` fixes the orientation of the multiplier.

## Representation choice

* Each mode is an independent address in PaperLib Fock space. The bosonic factor is an orthogonal Hilbert sum indexed by configurations of all the registers. The algebra of a finite region uses exactly its specified addresses, with arbitrary multiplicity from the unused factors. A complex gate is a finite star polynomial because the finite matrix units and CAR creators generate the finite factors. `grade` uses the gauge angle π and `regionParity` uses the product of the involutions 1 − 2a†a.
* `torus L` uses centered representatives of both coordinates. Gate formulas are copied at every cell origin with their original order and coefficients. Raw circuit equality fixes the lifts. `PlaneValue` compares a local input and output on every sufficiently large compatible volume, with literal equality. `quasiLocal` and `Induces` describe the continuous extension. The statement is phrased on local operators, so that existence of an extension is not an extra hypothesis. [Admissible.unique_action](Onsiteability/Plane.lean) proves existence and uniqueness of this extension, including parity on all odd elements. [Audit](../work/check/plane.log).
* A blocking is an arbitrary disjoint cover, with a representative in each block. The permitted upper bound can absorb displacement to that representative, and a product of qudits can be stored as one. Each ancillary factor must have a minimal projection fixed by left multiplication, which specifies a fixed vector with phase one. Products over disjoint even operators are graded tensor products in the common algebra. The exact equation uses the same circuit for every element. Choices may vary with the volume. One further period and one bound precede the quantifier over volumes.
* The disk convention uses closed Euclidean disks with arbitrary centers and real radii, a lattice cutoff between two concentric disks, angular arclength, half-open arc bins, and a fixed buffer dominating the circuit light cone. Both the arc and its complement must be long enough to separate the endpoints. Enlarging a uniform constant absorbs the fixed numerical factors. The source does not specify a metric binning. Extending a result about these disks to unrestricted irregular lattice domains or to the square prototypes used in the proof draft requires justification.
* The cutoff uses physical factors and optional ordinary fermion and boson matrix factors confined to its collar. The disk restriction is a [strict QCA](Onsiteability/Propagation.lean) agreeing with the input on the original core, with finite even support, exact identity on every unused register and bounded propagation in both directions. This admits the boundary-QCA ambiguity in the source. The original inputs and the boundary and interval representatives still have to be actual circuits. [Rationale for the revision](../work/restriction.md) records the relevant lines of both papers and the treatment of zero original modes. The witness contains no separate ancillary symmetry capable of cancelling an index.
* `IndexOneAt` compares the two squared overlaps in [Fidkowski et al., (26), (28) and Appendix A](https://arxiv.org/pdf/1703.07360#page=6) with the [rational-layer convention](../input/manuscript/input/arxiv-2507.21267v1/source/supplement.tex). The one-mode matrix units in fixed order form occupation matrix units up to signs. Each side uses the same unnormalized trace on the ring and the same two operator bases. Multiplying both sums by the same basis and trace normalization does not affect equality. This test includes odd operators. [The basis and normalization audit](../work/check/index.log) proves this concrete basis complete, checks the finite trace, and proves equivalence with unit normalized overlap ratio. [The tensor audit](../work/check/tensor.log) handles independent identity registers. The further comparison with an intrinsic support-algebra index at a local cut is still outstanding.
* The defect equals the value of the boundary circuit, including phase. The only changes of an interval cutoff are localized endpoint factors, each homogeneous and together even. The very same interval operator must factor into the left and right circuits with overlap confined to the middle. The `gamma` product is (45). `deltaL` is (60). In (57) the superscript on the second numerator term denotes conjugation by the transformed interval two-cochain, as in (49). The last denominator term likewise uses the two successive disk conjugations of the interval two-cochain. The whole-interval version `nonabelian_identity` verifies these orders. `nu_rephase_trivial_iff` keeps the left interval factor fixed. The cochain can depend on the chosen interval and disk, with all earlier choices retained.

## 题意复核

Owner 可按[实际类型](../work/check/statement.log)逐层检查。统一界先于所有盘，盘上的电路代表先于所有区间，区间内所有群元共用一次分解与三上链。等价两端没有交叉引用。原稿中的有限长边正规形、三角化、标量密度分解和辅助对称化步骤均未加入题面。上面的具体几何、矩阵扩充和指标归一化约定需要人审。题面类型检查与整题证明分别记录。

## Proof status

[The proof](Onsiteability/AtlasResult.lean) establishes `atlas96 : Atlas96` for every finite quotient. [Necessity](Onsiteability/Necessity.lean) constructs a common trivial defect from the stable action. [The graded disk](Onsiteability/GradeResult.lean) and [the scalar disk](Onsiteability/ScalarResult.lean) give the forward implication using the same vanishing hypothesis. [The paired version](Onsiteability/MatchedResult.lean) puts both computed restrictions and the all-arc witness on one physical disk with a common comparison bound. The [independent audit](../work/check/atlas-result-audit.log) prints the definitions, both proof types and the expanded equivalence. All three final declarations use only `propext`, `Classical.choice` and `Quot.sound`. The [older odd-order result](Onsiteability/OddOrderResult.lean) remains available separately.

### Disk restriction · 盘限制的版本

The first draft `d62b5d0` required `Implemented` for each chosen disk lift. [Shirley et al.](../input/manuscript/input/arxiv-2507.21267v1/source/main.tex) lines 134, 151 and 170 distinguish the existence of a truncation of a circuit from the freedom to modify it by a one-dimensional boundary QCA. [Chavda–Kobayashi](../input/manuscript/input/arxiv-2608.12455v3/source/draft.tex) lines 528 and 539–549 use that freedom and then truncate an actual defect circuit. Commit `8c45322` changed this clause of `Restriction.Agrees` to [DiskQCA](Onsiteability/Propagation.lean). It retains exact core agreement, finite even support and uniform propagation in both directions. The input family, boundary defects and interval implementations retain their circuit requirements. The [version note](../work/restriction.md) explains why necessity for a disk QCA gives no disk circuit on the remaining registers after ancillary cancellation.

## When the collar is enlarged · 扩充时点

This distinction affects necessity. The Atlas card explicitly mentions ordinary stabilization of the boundary circuit representatives. It does not separately spell out the timing of every new matrix factor relative to choosing the disk lifts. The meaning must be reviewed against the intended one-dimensional index calculus.

| Choice | Available when choosing the disk lift | Grading used for its defect | Scope |
| --- | --- | --- | --- |
| [Vanishing](Onsiteability/Restriction.lean) | Original system and ordinary bounded matrix factors confined to the collar, including complex fermions | Parity of those actual registers | [Both directions](Onsiteability/AtlasResult.lean) for the current disk QCA convention |
| [After.Vanishing false](Onsiteability/After.lean) | Physical registers only | Initial physical parity, then full parity including the added registers | [Sufficiency](Onsiteability/TimingResult.lean) by the honest enlarged section |
| [After.Vanishing true](Onsiteability/After.lean) | Physical registers with optional bosonic devices | Same full grading rule after the initial test | [Sufficiency](Onsiteability/TimingResult.lean) with the same full grading |
| [Bare.Vanishing](Onsiteability/Bare.lean) | Physical registers throughout and a disk circuit | Physical parity | [Sufficiency](Onsiteability/TimingResult.lean) without test ancillas |
| [Late.Vanishing](Onsiteability/Late.lean) | Original system and any bosonic padding. Extra fermions may enter the circuit calculus only after the defect is computed. | Original fermion parity | [Sufficiency when the selected section is multiplicative](Onsiteability/TimingResult.lean) |

In all predicates the input is the original action. The disk must agree on its full physical core. The collar admits no independent auxiliary symmetry with inverse index. Only one common witness is used at each stage. All extra modes used for the onsite conclusion have honest parity representations in every reading.

The [local wall analysis](../input/patch/wall.md) proposes separating the predicates by pulling back a purely bosonic wall-translation symmetry along the quotient from the cyclic group of order four to that of order two. The [coefficient proof](Onsiteability/WallCoefficient.lean) verifies the entire four-by-four cochain equation. If the original index is two on odd-odd label pairs and one otherwise, a strictly positive rational correction is impossible, while the odd-label value √2/2 works over the enlarged value group. The [audit](../work/check/convention.log) also checks the change of defect when an extra mode is merely counted in the grading. These results do not prove the microscopic wall model, its index or its onsiteability.

必要性定理的适用范围是**选盘提升时已经可以使用普通边带矩阵因子**。若只在原缺陷通过完整指标检验后才开放费米因子且随后采用完整分次，应查 `After.Claim false` 或 `After.Claim true`。若后续盘共轭在新增模式上仍为恒等，应查 `Late.Claim`。[时点专项](../work/check/timing-result-audit.log)核过两种 `After` 与 `Bare` 的一般充分性。`Late` 只覆盖所选截面本身为同态的情形。盘级必要性不覆盖这四种读法或 `d62b5d0` 的强盘电路要求。

### Two post-defect conventions

The paper-96 timing proposal (coordination note of 2026-12-12) and `Late.Vanishing` agree on evaluating the physical defect before adding new fermions. They use **different** disk conjugations after that evaluation.

* In `Late.Vanishing` at `ad3ed7d`, `IntervalChoice.Valid` still uses the original `a.disk` on the enlarged system. An interval gate may contain an even product of one old and one new odd operator. The old parity alone need not commute with this product.
* In the paper-96 timing proposal, one first computes the physical defect, then extends the disk lift by the section of an honest onsite action on new factors and uses the product of old and new parities. [defect_pad_disjoint](Onsiteability/Padding.lean) explains why the initial defect survives. Its companion `interval_pad` assumes that all old interval data are supported in the original region. This does not compare interval choices that already mix the old and new registers.

The proposed separation by the first index layer applies to either timing of subsequent interval conjugations. We make no identification of the later tests, particularly in a nonsplit extension. The main `Vanishing` admits new collar factors when the disk lifts themselves are chosen.

### Updated local terminology

In the [atlas-96 synthesis at bf6a0b10](../input/continuation/proof.md), the notation for the operation performed by `Late.Vanishing` is **spectator**, $\mathsf Z_{\rm sp}$. Its name in the Lean code predates this distinction. The synthesis reserves $\mathsf Z_{\rm late}$ for the version which keeps a full effective grading after extension. The [spectator argument](../input/continuation/spectator.md) discusses a proposed failure of sufficiency even at positive fermion density. The [native-mode argument](../input/continuation/native.md) concerns necessity without test ancillas at positive density. Neither has been mechanically verified here. The main predicate still corresponds to $\mathsf Z_{\rm col}$. The [current root audit](../work/check/result.log) prints the main statement, its outstanding implication and the alternative declarations separately.

### Verified implications

* [Timing audit](../work/check/timing.log) proves `Bare.Vanishing → After.Vanishing false → After.Vanishing true → Vanishing`, as well as `Bare.Vanishing → Late.Vanishing`. An `After.Test` has a circuit only on the enlarged net. Its index and support are tested on the smaller net. `After.Test.col` derives that the same circuit works on the extended section. No decomposition of the old defect into gates on the original net is assumed.
* [Section audit](../work/check/section.log) proves independence of the normalized section for `Vanishing` and both `After` variants. The same interval choice works with its original half schedules and rephasing cochain. The support and the finite propagation bound are unchanged.
* [Spectator audit](../work/check/split-spectator.log) proves extraction of the initial test from `Late` for any extension. If the **chosen section** is multiplicative, the same disk and intervals also give `After.Vanishing true`. The new kernel representation is trivial on that section and has the correct parity at the central element. This does not license replacing a general spectator section by a splitting.
* The `After` variants use literal disjoint additions within the existing site device format. In particular, an existing bosonic register is kept at its original dimension. Repacking it together with a second bosonic register at that site would require an explicit encoding isomorphism. The no-early-device version has the whole single device available at every belt site.

The [1144556c text](../input/supplement/proof.md) advocates a conservative reading for the original wording and describes a possible counterexample to its necessity. Nothing in these implications establishes the proposed counterexample. The mathematical choice of convention remains subject to review.
