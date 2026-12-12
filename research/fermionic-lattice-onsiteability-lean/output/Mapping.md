# 原文与证明对照 · Source map

[Atlas 96](../input/atlas/source/entry.md) fixes the question. The [manuscript snapshot](../input/manuscript/output/proof.md) is an argument to check. The [candidate](Statement.md) records the mathematical conventions used for the translation.

## Verified implication · 已证明的方向

| 原文位置 · Source | Lean declaration | 已核范围 · Scope |
| --- | --- | --- |
| Exact lattice action | [Admissible](Onsiteability/Periodic.lean), [Admissible.unique_action](Onsiteability/Plane.lean) | 精确周期规则决定唯一平面分次作用。The induced action includes odd operators. [Audit](../work/check/plane.log) |
| Allowed stabilization | [Reference, OnsiteAt, StablyOnsite](Onsiteability/Stable.lean) | 偶不变射线由左乘固定的极小投影刻画。The target equation is literal and uses one circuit for the whole group. |
| §5 (41), (45), (49), (57), (60) | [defect, gamma, nonabelian_identity, nu, delta](Onsiteability/Endpoint.lean), [nu_rephase_trivial_iff](Onsiteability/Rephasing.lean) | 已核全区间非交换恒等式与固定左半的重定相。The rephasing uses the same interval factorization. [Audit](../work/check/foundation.log) |
| One compatible vanishing condition | [Restriction, IntervalChoice, Vanishing](Onsiteability/Restriction.lean) | 一盘一组边界代表，后选区间。The index, associators, canonical discrepancy and scalar test refer to the same operators. [Definition audit](../work/check/statement.log) |
| [Necessity, restriction](../input/manuscript/work/necessity-route.md#restriction-of-a-circuit-conjugate) | [Blocking.dressed_rep](Onsiteability/BlockCut.lean), [vanishing_of_exact_disks](Onsiteability/ExactDisk.lean) | 整块截断给出真表示，真盘表示给出所有恒等见证。The latter step alone is conditional. |
| [Necessity, stabilization](../input/manuscript/work/necessity-route.md#stabilization-issue) | [cancel_onsite, OnsiteAt.exact_disk](Onsiteability/Necessity.lean) | 在盘核辅助代数上以相同的共轭消去真表示。Only finite collar factors remain in the disk calculus. |
| [Necessity, volume dependence](../input/manuscript/work/necessity-route.md#volume-dependence) | [Admissible.choose_volume, exact_disks_of_stablyOnsite, necessity](Onsiteability/Necessity.lean) | 每盘对全群和全盘核共用单个环面，绕开子列极限。This proves the entire reverse implication for the candidate. [Audit](../work/check/necessity.log) |

## Finite-volume correction · 有限体积相位

| 原文位置 · Source | Lean declaration | 已核范围 · Scope |
| --- | --- | --- |
| [Locality of truncation](../work/restriction.md) | [MatrixFactor.HasEntries.eliminate](Onsiteability/MatrixFactor.lean), [supported_iff](Onsiteability/Support.lean) | 显式扭转单费米模式并剥离不活动因子。A finite even unitary fixing the entire complement belongs to the specified local algebra. |
| [Scalar correction](../input/manuscript/work/finite-volume-route.md#scalar-correction) | [scalar_of_equal_ad](Onsiteability/ScalarLift.lean), [character_of_phase, correct_target](Onsiteability/Character.lean) | 全局域代数上的同一共轭只差标量，真表示的标量差是特征标。It is trivial on parity and is absorbed on one target block. |
| Same section | [OnsiteAdAt.to_exact, scalar_lift](Onsiteability/ScalarLift.lean) | 从已经给出的完整共轭作用恢复精确酉等式。This retains the partition, auxiliary representation, circuit and bounds. [Audit](../work/check/scalar.log) |

## Open direction · 待证方向

The [local sewing argument](../input/manuscript/work/local-sewing-route.md) still needs a passage from round disks to square faces, a finite-edge theorem with bounds fixed before the face scale, and comparison on a common padded graded system. The [scalar-density derivation](../input/manuscript/work/constructive-route.md) concerns a fixed periodic local density. It requires a separate argument connecting the original witness to its strong class. 上述精确相位恢复不产生所需共轭电路，不能据此推出充分性。
