(** Federer (1969), 4.1.32, p. 393: finish
    the original positive-cell decomposition in one
    top-dimensional coordinate plane. Start from the
    earlier finite simplex expressions, retain genuine
    signed unit regions, take their common face cuts,
    combine coefficients and select positive cells.
    Both exact mass additivity and the printed
    lower-plane intersection clause are conclusions.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct SmoothCompactSet CurrentSpaces CurrentMassSealed
  PolyhedralCurrentAlgebra PolyhedralCellDecompositionUP
  TopPolyhedralRegionExpressions TopPolyhedralCommonCellFamily ConvexCellPositiveSelection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TopPolyhedralConvexCellDecomposition.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable j:nat.
Local Notation n:=j.+1.
Local Notation Full:=(fun _:R_n R n=>True).
Local Notation hFull:=(fun (x:R_n R n) (_:True)=>@norm_full_domain_interior R
  (R_n R n) (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation C:=(@current_space R h2 n Full hFull n).
Variable K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) Full.

(** Source for [integral_top_polyhedral_convex_cell_decomposition]:
    every original positive top-degree integral chain
    in R^m has finitely many positive integer
    literal convex cells, with the exact current and
    mass sums and pairwise (m-1)-plane containment,
    the common-plane case of 4.1.32, p. 393.
    The original compact index need not be convex;
    zero chains and empty finite expressions remain. *)
Theorem integral_top_polyhedral_convex_cell_decomposition (T:C):
  @integral_polyhedral_current_class R h2 n n Full hFull K T->
  exists q (r:'I_q->nat) (S:'I_q->C),
    @is_integral_convex_cell_decomposition R h2 n j T q r S.
Proof.
move=>hT.
have[s [hMembers hValue]]:=@integral_top_polyhedral_unit_expression R h2 j K T hT.
pose I:finType:=[the finType of 'I_(size s)].
pose F (i:I):C:=nth 0 s i.
have hUnits:forall i,@is_top_polyhedral_signed_unit R h2 j K (F i).
  move=>i;apply:hMembers;exact:(mem_nth 0 (ltn_ord i)).
have hFiniteValue:T=\sum_(i:I) (1:R)*:F i.
  rewrite hValue (big_nth (0:C)) big_mkord.
  apply:eq_bigr=>i _;by rewrite scale1r.
have hReal:@polyhedral_current_subspace R h2 n n Full hFull K T.
  exact:integral_polyhedral_current_is_polyhedral hT.
have[J [E [L [c [hCells [hSupport [hPairs [hCurrent [hMass hInteger]]]]]]]]]:=
  @top_polyhedral_common_cell_family R h2 j K I F (fun _=>1) hUnits T hReal hFiniteValue.
have hIntegerInput:forall i:I,exists z:int,(1:R)=z%:~R.
  move=>i;exists (1:int);by rewrite rmorph1.
have[z hZ]:=choice (hInteger hIntegerInput).
have hCurrentInteger:T=\sum_(k:J) (z k)%:~R*:E k.
  apply:(eq_trans hCurrent);apply:eq_bigr=>k _;by rewrite hZ.
have hMassInteger:@CurrentMass.value R h2 n n Full hFull T=
    (\sum_(k:J) @CurrentMass.value R h2 n n Full hFull ((z k)%:~R*:E k))%E.
  apply:(eq_trans hMass);apply:eq_bigr=>k _;by rewrite hZ.
exact:(@integral_convex_cell_positive_selection R h2 n j J E L
  hCells hSupport hPairs z T hCurrentInteger hMassInteger).
Qed.

(** Source for [real_top_polyhedral_convex_cell_decomposition]:
    the corresponding original top-degree real chain
    has positive real coefficients and the same
    exact current, mass and support-intersection clauses,
    as required by the final paragraph of 4.1.32,
    p. 393. No integer, nonempty-index or
    normality premise is added to the original
    real polyhedral membership. *)
Theorem real_top_polyhedral_convex_cell_decomposition (T:C):
  @polyhedral_current_subspace R h2 n n Full hFull K T->
  exists q (r:'I_q->R) (S:'I_q->C),
    @is_real_convex_cell_decomposition R h2 n j T q r S.
Proof.
move=>hT.
have[s [hMembers hValue]]:=@real_top_polyhedral_unit_expression R h2 j K T hT.
pose I:finType:=[the finType of 'I_(size s)].
pose p (i:I):R*C:=nth (0,0) s i.
pose F (i:I):C:=(p i).2.
pose b (i:I):R:=(p i).1.
have hUnits:forall i,@is_top_polyhedral_signed_unit R h2 j K (F i).
  move=>i;exact:(hMembers (p i) (mem_nth (0,0) (ltn_ord i))).2.
have hFiniteValue:T=\sum_(i:I) b i*:F i.
  by rewrite hValue (big_nth ((0:R),(0:C))) big_mkord.
have[J [E [L [c [hCells [hSupport [hPairs [hCurrent [hMass hInteger]]]]]]]]]:=
  @top_polyhedral_common_cell_family R h2 j K I F b hUnits T hT hFiniteValue.
have[q [index [S [_ [_ hDecomposition]]]]]:=
  @real_convex_cell_positive_selection R h2 n j J E L hCells hSupport hPairs
    c T hCurrent hMass.
exists q,(fun k=>`|c (index k)|),S;exact:hDecomposition.
Qed.
End TopPolyhedralConvexCellDecomposition.
