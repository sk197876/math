(** OpenAI (2026), Proposition 4.3. Integrate the restriction
    of the projected tilt by returning to the bundle. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra normedtype.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  InnerMetric InnerNorm InnerCauchy InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  TraceDefinition TraceCyclic HomInner HomInnerCoordinates HomInnerTrace OrthonormalFamilies
  FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomNormBound HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors
  AllardGrassmann AllardProjectionGapDecomposition.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear
  TangentConeUP EuclideanSubmanifoldUP NormDifferentialLocal.
From Allard Require Import AllardFiniteTangentProjector.
From OpenAI2026aer Require Import CoordinateGradient.

From Federer Require Import RealMetricBackground MetricSubsetBackground MetricClosedBalls
  FunctionLatticeUP CompactSupportFunctionUP CompactSupportFunctionLattice.
From OpenAI2026aer Require Import ChartPullback.

From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP RadonCompactScalarIntegral MeasureRestriction MeasurePushforward
  RealSubsetIntegralGraph MeasureSubsetIntegral.
From Federer Require Import RestrictedIntegralIdentity BorelRegularMeasureUP
  BorelFiniteRealProduct CharacteristicFunctionUP CharacteristicFunctionSealed
  CharacteristicBorel PushforwardMeasurableSets MeasureSupport.

From Federer Require Import MeasureAlmostUP MeasureAlmostBasic PartialFunctionUP
  PartialFunctionPreimages PartialFunctionBasic MeasurableFunctionUP BorelFunctionUP BorelFunctionBasic
  TopologicalBorel SummableRealArithmetic.
From OpenAI2026aer Require Import RealIntegrals.

From Federer Require Import MeasureDensity MeasureIntegralUniqueness RadonBorelRegularity
  RealTotalCharacteristicBounds StieltjesDaniellIntegral.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import WeightedImage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FarIntegral.
Variables (R : realType) (m n : nat).
Local Notation T := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Variables (S W : set X) (A K : set Y) (phi : V -> T) (psi : T -> V).
Local Notation patch := (psi @` K).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r patch)).
Local Notation probe := (@compactly_supported_continuous_functions R Y).
Local Notation back := (aer_chart_lift phi psi K).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (ck : compact K) (ka : K `<=` A).
Local Notation line := (real_line_metric R).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).


Variable Z : topologicalType.
Variable mu : set Z -> \bar R.
Hypotheses (mm : is_measure mu) (rm : is_radon_measure mu).
Variable p : Z -> X.
Hypothesis cp : continuous p.
Variable w : Z -> line.
Hypotheses (wn : forall z, 0 <= w z) (cw : continuous w).

Variable G : set Z.
Hypothesis bg : borel_set G.
Local Notation D := (measure_with_density mu (real_total_integrand w)).
Local Notation P := (measure_pushforward p (measure_restrict D G)).
Local Notation chi := (@CharacteristicFunction.value R Z G).
Local Notation law := (@CharacteristicFunction.laws R Z G).
Local Notation test f := (fun z : Z => back f (p z) * chi z).
Let cid0 : continuous (@id Z) := fun z => @cvg_id Z (nbhs z).

Local Lemma borel (f : Y -> line) :
    continuous f -> is_borel_function (test f : Z -> line).
Proof.
move=> cf.
have bf := aer_chart_lift_borel chart ck ka (continuous_borel_function cf).
exact (borel_finite_real_product
  (borel_function_composition (continuous_borel_function cp) bf)
  ((@borel_iff_characteristic_borel R Z G).1 bg)).
Qed.

(** Source for [aer_contact_far_integral]: blueprint
    eq:ct:separated-estimate. The characteristic function of
    the fixed far set multiplies the test before projection. *)
Theorem aer_contact_far_integral (f : Y -> line) (a : R) :
    continuous f ->
    int mu (fun z => back f (p z) * chi z * w z) a ->
    radon_value (coord P) f = a.
Proof.
move=> cf iv.
have md : is_measure D := @aer_weighted_image_measure R Z Z mu mm id w wn.
have bd A0 (ba : borel_set A0) : measure_measurable D A0 :=
  @aer_weighted_image_borel R Z Z mu mm rm id cid0 w wn A0 ba.
have val : int D (test f) a := @aer_weighted_image_integral R Z Z mu mm rm id
  cid0 w wn cw (test f) a (borel cf) iv.
have on z (gz : G z) : test f z = back f (p z).
  by rewrite (characteristic_on_set law gz) mulr1.
have off z (gz : ~ G z) : test f z = 0.
  by rewrite (characteristic_off_set law gz) mulr0.
have sub := (@real_subset_integral_total R Z D G (fun z => back f (p z))
  (test f) a%:E on off).2 val.
have mg := measure_restrict_is_measure md G.
have image := @aer_real_pushforward R Z (measure_restrict D G) mg X p (back f) a
  ((@restricted_integral_zero_extension_iff R Z D md G _ a%:E (bd _ bg)).2 sub).
have under := @measure_pushforward_is_measure R Z X p _ mg.
have bp := closed_borel_set (compact_closed (@metric_hausdorff R X)
  (aer_chart_compact_image chart ck ka)).
have meas : measure_measurable P patch.
  apply: pushforward_measurable_from_preimage; apply: measure_restrict_measurable.
  exact (bd _ (borel_function_preimage (continuous_borel_function cp) bp)).
exact (radon_valueP (aer_chart_lift_integral under meas image)).
Qed.

(** Source for [aer_contact_far_test]: blueprint eq:ct:separated-estimate.
    Only the part over the chart needs to be compact on the
    support of the original measure. *)
Theorem aer_contact_far_test (C : set Z) (f : Y -> line) :
    compact C -> (forall z, measure_support mu z -> patch (p z) -> C z) ->
    continuous f ->
    int mu (fun z => back f (p z) * chi z * w z) (radon_value (coord P) f).
Proof.
move=> cc inside cf.
have [M bound] := @compact_real_bounded R (f @` K)
  (continuous_compact (continuous_subspaceT cf) ck).
have mn : 0 <= Num.max 0 M by rewrite le_max lexx.
have high z : `|test f z| <= Num.max 0 M.
  case: (pselect (G z))=> gz; last by
    rewrite (characteristic_off_set law gz) mulr0 normr0.
  rewrite (characteristic_on_set law gz) mulr1.
  case: (pselect (patch (p z)))=> px; last by
    rewrite (aer_chart_lift_off phi f px) normr0.
  rewrite (aer_chart_lift_on phi f px).
  have hit : K (phi (p z)).
    by move: px=> [x kx eq]; rewrite -eq (norm_coordinate_cancel chart (@ka _ kx)).
  by rewrite le_max (bound _ (imageP f hit)) orbT.
have wh z (sz : measure_support mu z) (nz : test f z != 0) : C z.
  apply: (inside _ sz); case: (pselect (patch (p z)))=> // out.
  by rewrite (aer_chart_lift_off phi f out) mul0r eqxx in nz.
have [a [val _]] := @aer_weighted_test R Z Z mu mm rm id cid0 w wn cw C cc
  (test f) (Num.max 0 M) (borel cf) mn high wh.
by rewrite (@aer_contact_far_integral f a cf val).
Qed.
End FarIntegral.
