(** Menne (2013), Lemma 3.6, p. 725. Use a Borel
    version of the Lebesgue measurable gradient when
    composing it with the averaged coefficient and translations. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanBallVolume
  EuclideanRankOneInner FiniteCoordinates HomCompositionDeterminant Hom
  InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness RealNormUP NormMetric
  FiniteNormMetricPolish CoveringFamilyUP MetricClosedBalls TopologicalBorel BorelFunctionUP BorelRegularRestriction
  BorelRegularMeasureUP MeasureUP MeasureBasic MeasureSplit MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  LusinBorelVersion CountablyMeasurableBasic MeasurableFunctionUP MeasurableAlmostModification
  PartialFunctionBasic MeasureLpNorm MeasureLpNormAlmostEquality.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BallGradientBorelRepresentative.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation E := (real_norm_metric_space hN).
Local Notation T := (inner_metric_space hX).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (a : T) (r : R).
Hypothesis hr : 0 < r.
Local Notation B := (metric_open_ball a r).
Local Notation mu := (measure_restrict Leb B).
Local Notation hm := (measure_restrict_is_measure hLeb B).
Local Notation M F := (is_measure_measurable_function mu (partial_function_total (F : T -> E))).
Local Notation L p F := (measure_lp_norm mu N p (partial_function_total (F : T -> E))).

Theorem menne_3_6_ball_gradient_borel_version (F : T -> E) :
  M F ->
  exists W : T -> E, is_borel_function W /\
    measure_almost_everywhere mu [set x : T | F x=W x] /\
    forall p, 1 <= p -> L p F=L p W.
Proof.
move=> hF.
have hBase := @hom_rank_one_baseP R X Y m k ex
  (@coordinate_basisP R m) ey (@coordinate_basisP R k).
have [D [hCount hDense]] := @finite_norm_metric_separable R H N hN _ _ hBase.
have hReg := @borel_regular_restrict_borel R T Leb hLeb (@euclidean_lebesgue_borel_regular R m) B
  (open_borel_set (metric_open_ball_open a r)).
have hVol : (mu setT < +oo)%E.
  rewrite /measure_restrict setIT.
  have e : B=[set x : T | `|x-a| < r].
    by apply/seteqP; split=> x; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE inner_norm_topologyE.
  by rewrite e euclidean_ball_measure // ltry.
have hFin := @finite_measurable_set_countably_measurable R T mu setT (measure_measurable_whole hm) hVol.
have [W [hW hEq]] := @lusin_borel_version_metric R T E mu hm hReg D (partial_function_total F) 0
  hCount hDense hF hFin.
exists W; split; first exact hW.
split.
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hEq)=> x [v [hv hw]].
  change (F x=W x).
  exact: etrans hv (esym hw).
move=> p hp.
have hWM := @measurable_function_almost_equal R T E mu hm _ _ hF hEq.
exact: (@measure_lp_norm_almost_equal R T H N hN mu hm p _ _ hp hF hWM hEq).
Qed.
End BallGradientBorelRepresentative.
