# Interval factorization · 区间分解

These results address the [buffer and factorization argument](../input/supplement/pentagon.md#缓冲和分解) for the actual [Lean witness](Onsiteability/Restriction.lean). They use the full finite mixed algebra throughout. The order of the two conjugations is fixed by [delta](Onsiteability/Endpoint.lean).

## Exact factorization · 保相位的分解

[ValidCircuit.split_cone](Onsiteability/ConeSplit.lean) takes an increasing sequence of sets $A_j$ that contains each one-step neighborhood of the preceding set. Apply the circuit from right to left. At depth $j$ retain on the left all gates of the next layer supported in $A_{j+1}$. A remaining gate misses $A_j$, so it commutes with the left factor already obtained. This produces an equality of unitaries $X=X_LX_R$. Both lengths are the original depth, counting empty layers. No extra coloring is needed.

[Cut.split_cutoff](Onsiteability/ArcSplit.lean) gives this result for every split of the selected arc cutoff. The right factor stays on its original half. An enlargement by $8r^2$ suffices on the left for depth and range bounded by $r$. [Restriction.cut_factors](Onsiteability/IntervalSplit.lean) does this simultaneously for the entire table. [Restriction.assemble_factors](Onsiteability/SelectedInterval.lean) starts only with disk agreement and `After.Initial`. A single honest extension and a single table of exact four-layer circuits give factorizations at **all** admissible cuts of **all** long arcs, with trivial endpoint adjustments. The bound $R\ge\operatorname{beltBound}(\operatorname{regularBound}(B,r))$ suffices. The theorem stops at `Factors`.

## Discrepancy · 式 (60) 的内部切点

Write $a,b$ for the endpoints, $w=\operatorname{buffer}(r)/2$. On the arc $[a+w,b-w)$ the two conjugations in (60) agree on **even** inputs. [PatchCone](Onsiteability/PatchCone.lean) first follows a disk conjugation of range $r^2$ in the full disk and then the boundary circuit for another $r^2$. Sites of that cone off the belt are retained in the support estimate. [ArcMiddle](Onsiteability/ArcMiddle.lean) proves that its belt part lies inside the cutoff and misses both caps. [InteriorAction](Onsiteability/InteriorAction.lean) uses the original defect relation and the **product** of the two endpoint changes, which has even parity when both factors are odd. Regional parity acts trivially on the even input after the first conjugation.

For two factorizations $XY=X'Y'$, the unitary $X^{-1}X'=Y(Y')^{-1}$ belongs to the intersection of the two left and right support bounds. [FactorDifference](Onsiteability/FactorDifference.lean) uses the actual local algebra intersection and the arc geometry to bound this intersection by the above middle arc. [DeltaSplit](Onsiteability/DeltaSplit.lean) cancels the common action on the quotient. Equation (60) is unchanged exactly. With the same left associators, (57) is unchanged as well. These statements allow different split points but require the same total interval cochain.

## Uniform margin · 扩界与相容选择

[IntervalRetain](Onsiteability/IntervalRetain.lean) retains the original active devices and proves that the cutoff circuit of every interval is unchanged, gate for gate. [MoveCut](Onsiteability/MoveCut.lean) and [Repartition](Onsiteability/Repartition.lean) concatenate the two supplied half circuits, including any endpoint adjustments already represented by them, then split again at any newly admissible cut. This gives depth at most $2r$. Both new factors obey the old support bounds used in the discrepancy argument.

[IntervalChoice.Valid.move and vanishing_iff_margins](Onsiteability/IntervalMargin.lean) prove that the original vanishing condition permits every sufficiently large uniform bound, every admissible split and at least two spare layers on each half. The old starting witness may have saturated its bound. The disk and table are still chosen before the interval. The equality of the old and new interval, discrepancy, four-operator and cochain is part of the result. [Audit](../work/check/interval-geometry.log).

首层指标给出同盘同电路的区间分解。任一既有完整见证可以换到更大的统一界与任意合规切点，保留相位检验。此处没有从首层指标推出完整消失，也没有比较两个不同盘提升的四上闭链类。
