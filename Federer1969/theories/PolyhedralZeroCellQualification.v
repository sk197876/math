(** Federer (1969), 4.1.32, p. 393. The printed positive-coefficient
    convex-cell conclusion in degree zero fails for the literal
    affine-image cell definition. Every affine
    image of E^0 restricted to a measurable set
    in R^0 is zero or a positive point current.
    The actual negative point current is integral
    polyhedral but is not a positive sum of these
    literal cells. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import MeasureUP
  Hom AffineMaps RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ContinuousMultilinearZero CurrentSpaces CurrentEvaluation
  CurrentPointEvaluation EuclideanAffineSmooth CurrentCartesianMapPullback
  CurrentDirac DiracCurrentBounds CurrentSupportGeometry CurrentCompactElementaryPushforwards
  CurrentCompactPushforwardAlgebra CurrentJoinAffineSourcePushforward
  OrientedSimplexCurrentSealed OrientedSimplexCurrentLaws
  EuclideanFundamentalCurrent EuclideanFundamentalCurrentPoint EuclideanLebesgueDimensions
  EuclideanCharacteristicCurrent EuclideanCharacteristicRestriction
  EuclideanRestrictedCompactSupport CurrentSupportExtensionality
  PolyhedralCurrentAlgebra PolyhedralCurrentUnion PolyhedralSimplexUnion
  PolyhedralConvexCellDefinitions.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PolyhedralZeroCellQualification.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Local Notation X:=(R_n R 0%N).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R 0%N)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R 0%N)).
Local Notation Full:=(fun _:X=>True).
Local Notation hFull:=(fun (x:X) (_:True)=>@norm_full_domain_interior R X NX x).
Local Notation C:=(@current_space R h2 0%N Full hFull 0%N).
Local Notation D:=(@dirac_current R h2 0%N Full hFull 0).
Local Notation Leb:=(@euclidean_lebesgue_measure R 0%N).
Local Notation Restricted:=(fun W hW=>@euclidean_fundamental_restricted_current
  R h2 0%N W hW).

(** Source for [zero_dimensional_restricted_current_cases]:
    literal zero-dimensional cells in the fifth and
    sixth propositions of 4.1.32, p. 393,
    start from E^0 restricted to a set in
    the one-point source. This actual current is
    delta_0 or zero; compactness and finitely many
    inequalities are unnecessary for this stronger fact. *)
Theorem zero_dimensional_restricted_current_cases (W:set X)
    (hW:measure_measurable Leb W):Restricted W hW=0 \/Restricted W hW=D.
Proof.
case:(pselect (W 0))=>hContains.
- right;have hWhole:W=setT.
    apply/seteqP;split;first by [].
    move=>x _;rewrite (@zero_arity_arguments_unique R x 0);exact:hContains.
  subst W.
  rewrite -euclidean_characteristic_current_restriction
    euclidean_characteristic_current_whole.
  exact:euclidean_fundamental_current_point.
- left;have hEmpty:W=set0.
    apply/seteqP;split;last by move=>x [].
    move=>x hx;apply:hContains.
    by rewrite -(@zero_arity_arguments_unique R x 0).
  subst W.
  apply:(@current_empty_support_iff_zero R h2 0%N 0%N Full hFull _).1.
  exact:(@compact_euclidean_restricted_support R h2 0%N set0 hW
    (@compact0 (real_norm_metric_space hNX))).
Qed.

(** Source for [literal_zero_convex_cell_value]: each
    literal affine image of E^0 restricted to
    a set is zero or delta_0 in R^0.
    This tests the cell definition preceding the
    positive-coefficient assertion of 4.1.32, p. 393. *)
Theorem literal_zero_convex_cell_value (W:set X)
    (hW:measure_measurable Leb W) (f:X->X) (hf:is_affine_map f)
    (hCompact:@compact (real_norm_metric_space hNX)
      (@current_support R h2 0%N Full hFull 0%N (Restricted W hW))):
  @current_join_affine_current R h2 0%N 0%N f hf 0%N
    (Restricted W hW) hCompact=0 \/
  @current_join_affine_current R h2 0%N 0%N f hf 0%N
    (Restricted W hW) hCompact=D.
Proof.
case:(zero_dimensional_restricted_current_cases hW)=>hValue.
- left;apply:current_compact_map_pushforward_zero;exact:hValue.
- right.
  pose hPoint:=@current_compact_dirac_support R h2 0%N Full hFull 0 Logic.I.
  pose hGlobal:=@euclidean_affine_map_smooth R 0%N 0%N Full hFull f hf.
  pose hSmooth:=@current_cartesian_factor_open_class R 0%N 0%N Full hFull f hGlobal.
  pose hImage:=fun (x:X) (_:True)=>Logic.I.
  have hInput:=@current_compact_map_pushforward_congruence R h2 0%N 0%N
    Full Full hFull hFull f hImage hSmooth 0%N
    (Restricted W hW) D hCompact hPoint hValue.
  have hMap:=@current_compact_map_dirac_image R h2 0%N 0%N
    Full Full hFull hFull f hImage hSmooth (0:X) Logic.I hPoint.
  rewrite /current_join_affine_current hInput hMap.
  by rewrite (@zero_arity_arguments_unique R (f 0) 0).
Qed.

(** Source for [negative_zero_point_integral_polyhedral]:
    the actual -delta_0 is in the original
    additive polyhedral group of 4.1.22, p. 379.
    This is the input used to test the
    unqualified degree-zero cell statement in 4.1.32,
    p. 393. *)
Theorem negative_zero_point_integral_polyhedral:
  @is_integral_polyhedral_current R h2 0%N 0%N Full hFull (-D).
Proof.
apply:integral_polyhedral_union_negate.
have hSimplex:=@integral_polyhedral_simplex_union R h2 0%N 0%N
  (fun _:'I_1=>(0:X)).
by rewrite oriented_simplex_current_point in hSimplex.
Qed.

(** Source for [negative_zero_point_not_positive_cells]:
    the actual negative point current is not
    a positive sum of literal zero-cells. The
    proof tests the actual current at a compact
    scalar test taking value one at zero.
    This contradicts the positive-coefficient conclusion of
    4.1.32, p. 393, in degree zero. *)
Theorem negative_zero_point_not_positive_cells q (a:'I_q->R) (S:'I_q->C):
  (forall i,0<a i)->(forall i,S i=0 \/S i=D)->
    -D<>\sum_i a i*:S i.
Proof.
move=>hPositive hCells hRepresentation.
have[psi hUnit]:=@dirac_current_unit_test R h2 0%N Full hFull 0 Logic.I.
pose evaluate:=@current_point_evaluation R h2 0%N 0%N Full hFull psi.
have hUnitEvaluate:evaluate D = 1.
  by rewrite /evaluate current_point_evaluation_values.
have hNonnegative:0<=\sum_i a i*evaluate (S i).
  apply:sumr_ge0=>i _;apply:mulr_ge0;first exact:ltW (hPositive i).
  case:(hCells i)=>hCell;rewrite hCell.
  - by rewrite linear0.
  - by rewrite hUnitEvaluate.
have hLeft:evaluate (-D)= -1.
  transitivity (-(evaluate D));first exact:(linearN evaluate D).
  by rewrite hUnitEvaluate.
have hRight:evaluate (\sum_i a i*:S i)=\sum_i evaluate (a i*:S i).
  exact:linear_sum.
have hTerms:(\sum_i evaluate (a i*:S i))=\sum_i a i*evaluate (S i).
  apply:eq_bigr=>i _;exact:linearZ.
have hAction:=eq_trans (esym hLeft)
  (eq_trans (congr1 evaluate hRepresentation) (eq_trans hRight hTerms)).
have hBad:0<=(-1:R) by rewrite hAction;exact:hNonnegative.
by rewrite ler0N1 in hBad.
Qed.

(** Source for [negative_zero_point_not_positive_affine_cells]:
    apply the actual negative-point obstruction directly
    to every finite family of the literal affine
    images of E^0 restricted to measurable sets.
    In particular it applies to the compact sets
    given by finitely many linear inequalities in
    the cell definition in 4.1.32, p. 393. *)
Theorem negative_zero_point_not_positive_affine_cells q (a:'I_q->R)
    (W:'I_q->set X) (hW:forall i,measure_measurable Leb (W i))
    (f:'I_q->X->X) (hf:forall i,is_affine_map (f i))
    (hCompact:forall i,@compact (real_norm_metric_space hNX)
      (@current_support R h2 0%N Full hFull 0%N (Restricted (W i) (hW i)))):
  (forall i,0<a i)->
  -D<>\sum_i a i*:@current_join_affine_current R h2 0%N 0%N (f i) (hf i) 0%N
    (Restricted (W i) (hW i)) (hCompact i).
Proof.
move=>hPositive;apply:negative_zero_point_not_positive_cells=>// i.
exact:literal_zero_convex_cell_value.
Qed.

(** Source for [oriented_zero_convex_cell_cases]: every
    literal original convex zero-cell in R^0 is
    zero or the positive unit Dirac current.
    This applies the source test to the exact
    independent cell definition from 4.1.32, p. 393. *)
Theorem oriented_zero_convex_cell_cases (S:C):
  @is_oriented_convex_cell R h2 0%N 0%N S->S=0 \/S=D.
Proof.
move=>[W [hRegion [f [hf ->]]]].
exact:literal_zero_convex_cell_value.
Qed.

(** Source for [negative_zero_point_not_literal_convex_cells]:
    the actual -delta_0 is not a positive
    finite sum of members of the exact original
    affine-image convex-cell class on R^0 in 4.1.32, p. 393. *)
Theorem negative_zero_point_not_literal_convex_cells q
    (a:'I_q->R) (S:'I_q->C):
  (forall i,0<a i)->
  (forall i,@is_oriented_convex_cell R h2 0%N 0%N (S i))->
    -D<>\sum_i a i*:S i.
Proof.
move=>hPositive hCells;apply:negative_zero_point_not_positive_cells=>// i.
exact:oriented_zero_convex_cell_cases (hCells i).
Qed.

(** Source for [negative_zero_point_obstructs_both_decompositions]:
    4.1.32, p. 393, final two paragraphs. The negative unit point in
    R^0 belongs to both polyhedral classes of 4.1.22. Neither positive
    natural coefficients nor positive real coefficients can express
    it as a sum of the affine-image zero-cells defined on p. 393. *)
Theorem negative_zero_point_obstructs_both_decompositions:
  @is_integral_polyhedral_current R h2 0%N 0%N Full hFull (-D) /\
  @is_polyhedral_current R h2 0%N 0%N Full hFull (-D) /\
  (forall q (r:'I_q->nat) (S:'I_q->C),
    (forall i,(0<r i)%N)->
    (forall i,@is_oriented_convex_cell R h2 0%N 0%N (S i))->
    -D<>\sum_i (r i)%:R*:S i) /\
  (forall q (a:'I_q->R) (S:'I_q->C),
    (forall i,0<a i)->
    (forall i,@is_oriented_convex_cell R h2 0%N 0%N (S i))->
    -D<>\sum_i a i*:S i).
Proof.
split;first exact:negative_zero_point_integral_polyhedral.
split;first exact:(@integral_polyhedral_union_is_polyhedral R h2 0%N 0%N
  Full hFull (-D) negative_zero_point_integral_polyhedral).
split;last exact:negative_zero_point_not_literal_convex_cells.
move=>q r S hr hS.
have hPositive i:0<((r i)%:R:R) by rewrite ltr0n;exact:hr i.
exact:(@negative_zero_point_not_literal_convex_cells q
  (fun i=>(r i)%:R) S hPositive hS).
Qed.
End PolyhedralZeroCellQualification.
