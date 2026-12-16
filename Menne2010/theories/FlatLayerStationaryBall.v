(** Menne (2010), 3.1, p. 379.
    The normal projection of the support in the open ball is
    discrete and relatively closed. Each parallel slice has
    constant natural density and the corresponding restriction
    of Hausdorff measure, with positive multiplicity on the support. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric Hom EuclideanBlockLinearMaps
  MetricDensities PartialFunctionUP MeasureUP MeasureAlmostUP MeasureSupport HausdorffMeasure.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardRectifiableSeries.
From Menne2010 Require Import FlatLayerBallProjection FlatLayerNormalProjection.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerStationaryBall.
Variables (R : realType) (k l : nat).
Local Notation E n := (R_n R n).
Local Notation P n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (P (k+l))).
Local Notation F n := (real_norm_metric_space (inner_norm_real_norm (P n))).
Local Notation GB := (grassmann_bundle R (k+l) k).
Variables (V : set GB -> \bar R) (T : projection_grassmann R (k+l) k).
Local Notation mu := (varifold_weight V).
Local Notation S := (measure_support mu).
Local Notation proj := (set_val T : Hom (E (k+l)) (E (k+l))).
Local Notation normal := (fun x : X => (x-proj x : X)).
Variables (a : X) (r : R).
Local Notation U := [set x : X | mdist a x < r].
Local Notation projected := (normal @` (U `&` S)).
Local Notation slice x := (U `&` [set z : X | proj (z-x) = z-x]).

Theorem menne_3_1_stationary_ball :
  is_integral_varifold V -> 0 < r -> is_stationary_in V U ->
  measure_almost_everywhere_on V ((@grassmann_bundle_point R (k+l) k) @^-1` U)
    [set z | z.2 = T] ->
  [ /\ (exists H : set X, closed H /\ projected = (normal @` U) `&` H),
    (forall y, projected y ->
      exists W : set X, [ /\ open W, W y & W `&` projected = [set y] ]) &
    forall x, U x -> exists m : nat,
      [ /\ (S x <-> (0 < m)%N),
        (forall z, slice x z -> partial_function_graph (metric_density k mu) z (m%:R)%:E) &
        forall A : set X, A `<=` slice x ->
          mu A = ((m%:R)%:E * @hausdorff_measure R X k A)%E ] ].
Proof.
move=> integral_V r0 stationary fixed_T.
have [F0 [J0 [_ kernel [cq ball] [_ [masses [rel_closed discrete]]]]]] :=
  @menne_flat_layer_ball_projection R k l V T a r integral_V r0 stationary fixed_T.
pose q := hom_comp (@euclidean_last_block_map R k l) F0.
have rel_q : exists H : set (F l), closed H /\
    (q : X -> F l) @` (U `&` S) = ((q : X -> F l) @` U) `&` H.
  by rewrite ball.
have [closed_perp discrete_perp] := @menne_flat_layer_normal_support_transfer R k l T q cq kernel
  U (U `&` S) (fun x hx => hx.1) rel_q discrete.
split; [exact closed_perp | exact discrete_perp |].
move=> x hx.
have q_slice z : slice x z -> (U `&` [set w | q w = q x]) z.
  move=> [hz plane]; split; first exact hz.
  have zero := (kernel (z-x)).2 plane.
  change (hom_as_linear q (z-x) = 0) in zero.
  rewrite linearB !hom_as_linearE in zero.
  by apply/eqP; rewrite -subr_eq0 zero.
have [m [positive density masses_x]] := masses x hx.
exists m; split; first exact positive.
- by move=> z hz; have [in_U qz] := q_slice z hz; exact: density z in_U qz.
- by move=> A A_slice; apply: masses_x=> z hz; exact: q_slice z (A_slice z hz).
Qed.

End FlatLayerStationaryBall.
