(** OpenAI (2026), Lemma 8.1. Identification of the comparison average. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  HomInnerCoordinates AdjointUP Adjoint OrthonormalFamilies TraceDefinition TraceCyclic
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps
  TangentConeUP ScalarNormalizationRegularity NormDifferentialArithmetic NormDifferentialLinear.
From Federer Require Import NormCoordinateSystemUP NormCoordinateTangent
  ContinuousOperatorUP NormOperatorNormUP NormRegularityBilinear.
From OpenAI2026aer Require Import OperatorCalculus ChartJacobian.

From Federer Require Import NormDifferentialScalarProduct NormDifferentialLocal
  ProductInnerDifferential TraceDefinition.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From Federer Require Import EuclideanSubmanifoldUP EllipticScalarGradient.
From OpenAI2026aer Require Import ShapeTrace.
From MK2 Require Import HeightCurvatureSecondForm.
From Simon1983 Require Import ChartTangentDifferential WeightedCoordinateDivergence.
From OpenAI2026aer Require Import ChartCoordinates ChartTrace CoordinateTest
  FieldLocalisation CoordinateGradient TangentTensor.
From Federer Require Import NormMetric NormRegularityLocal
  NormClassOneRestriction NormClassOneActualField InnerNormInequalities NormCompactFunctionBound
  NormBoundedLinearTopology EuclideanDistributionMeasureContext.

From Federer Require Import TangentIsometryPartialJacobian OrthogonalMaps InnerNormDifferential.
From OpenAI2026aer Require Import InwardChartRadius BaseDistance.

From Federer Require Import MetricSubsetBackground MetricClosedBalls EuclideanBallVolume
  MeasureUP MeasureBasic MetricDensities MetricDensityNumericalBounds MeasureSupport
  PositiveRadiusLimits PositiveRadiusFiniteApproximation PartialFunctionUP MeasurePushforward
  InnerNearestUP CoveringFamilyUP.
From Federer1959 Require Import NearestPointDisplacements NearestPointContinuity.
From Allard Require Import AllardVarifolds AllardLocalVarifolds AllardCompactnessStatement.
From OpenAI2026aer Require Import NearestTube ProjectionMass InwardIsometry.

From Federer Require Import HausdorffMeasure BorelRegularMeasureUP TopologicalBorel
  SummableRealFunctionUP SummableRealArithmetic MeasureIntegralUP MeasureSubsetIntegral
  RealSubsetIntegralGraph MeasureAlmostUP.
From Allard Require Import AllardLocalIntegralDensity.
From OpenAI2026aer Require Import InwardDensityBalls InwardReferenceBalls
  InwardAverageBounds InwardAverageTest InwardMassSum InwardDual
  InwardCutoffProfile ChartPullback ProjectedComparison ReferenceArea.
From Federer Require Import HausdorffClosedCoverAgreement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardAverage.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Local Notation OI := (@euclidean_operator_norm R n m).
Local Notation GI := (@euclidean_operator_norm_is_norm R n m).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V).
Hypothesis chart : is_norm_coordinate_system GV GN S W A phi psi 2%N.
Variables (C : V -> Hom V E) (M : E -> H).
Hypotheses (cm : norm_class GN GO A M 1%N)
  (dc : forall y, W y -> has_norm_differential NV N W phi y (C y))
  (dm : forall x, A x -> has_norm_differential N NV A psi x (M x)).
Variables (U : set Y) (s rho : V -> R) (u : V -> V).
Hypotheses (dist : @aer_base_distance R n U m S W s rho u)
  (normal : @aer_inward_normal R m n A psi rho) (origin : A 0).
Local Notation B0 := (@euclidean_inner_product R m).
Local Notation j := (fun x => J (M x)).
Local Notation b := (psi 0).
Variables (k Q : R) (tube : @aer_nearest_tube R n m S U k).
Local Notation P := (@federer1959_nearest_point R n (closure S)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Variable V0 : set L -> \bar R.
Hypothesis var : allard_local_varifold V0.
Local Notation mu := (@local_varifold_weight R n m U V0).
Local Notation nu := (measure_pushforward P mu).
Local Notation carrier := (U `&` measure_support mu).
Local Notation ball r := (@metric_closed_ball R Y b r).
Local Notation patch r := (psi @` (@metric_open_ball R X 0 r)).
Local Notation c := (1/4:R).
Local Notation w := (euclidean_unit_ball_volume R m).
Local Notation volume x := (w*x^+m).
Local Notation offset := (fun x : V => NV (x-P x)).
Local Notation height r e := (forall x : Y, carrier x -> s (P x) < r^+2 -> offset x <= e*r).
Hypothesis density : partial_function_graph (metric_density m mu) b Q%:E.
Variables (K : set X) (F : V -> Hom V V).
Hypotheses (ow : open W) (ck : compact K) (ka : K `<=` A)
  (integral : is_local_integral_varifold V0)
  (proper : @aer_proper_on_support R n m U V0 P S)
  (smooth : is_norm_class_one_field NV NV U P F).
Local Notation area := (psi @` K).
Local Notation Ha := (@hausdorff_measure R Y m).
Local Notation back := (aer_chart_lift phi psi K).
Local Notation int mu0 f0 a := (is_measure_integral mu0 (real_total_integrand f0) a%:E).
Local Notation ref f0 a := (is_measure_subset_integral Ha S (real_total_integrand f0) a%:E).
Local Notation test r := (@aer_inward_continuous R Y S s r).
Local Notation far r := (forall y, S y -> ~ W y -> r^+2 <= s y).
Local Notation enter r := (forall x, N x < r -> K x).


(** Source for [aer_inward_patch_measures]: blueprint eq:in:localscalar.
    The two measures are finite on the compact patch and
    the projection is carried by the reference manifold. *)
Theorem aer_inward_patch_measures :
  is_measure nu /\ is_measure Ha /\
  (forall Z, borel_set Z -> measure_measurable nu Z) /\
  (forall Z, borel_set Z -> measure_measurable Ha Z) /\
  (nu area < +oo)%E /\ (Ha area < +oo)%E /\
  measure_almost_everywhere nu S.
Proof.
have mm := @hausdorff_measure_is_measure R Y m.
have mn := measure_pushforward_is_measure P (local_varifold_weight_is_measure integral.1).
have ps : area `<=` S.
  by move=> y [x kx <-]; exact (norm_coordinate_backward_membership chart (@ka _ kx)).1.
have cp := aer_chart_compact_image chart ck ka.
split=> //; split=> //; split.
- move=> Z bz; exact (aer_projected_base_measurable integral smooth bz).
split.
- move=> Z bz; exact (borel_regular_borel_measurable mm (@hausdorff_measure_borel_regular R Y m) bz).
split.
- exact (@aer_projected_mass_finite R n m U V0 integral.1 P S area area proper cp ps (@subset_refl Y area)).
split; first exact (aer_reference_area_finite chart ck ka cm dc dm).
exact (@aer_inward_projected_surface R Y S L V0 (fun z => P (pt (set_val z)))
  integral.1.1 (fun z => aer_tube_range tube (set_valP z))).
Qed.

Variables (f df : R -> R) (M0 : R).
Hypotheses (profile : aer_inward_profile f df M0) (q1 : 1 <= Q).
Local Notation fixed r e := (@aer_inward_fixed_weight R m f r e).

(** Source for [aer_inward_fixed_average]: blueprint eq:in:localscalar.
    The projected mass average of a fixed profile differs
    from Q by at most one quarter at every sufficiently small
    radius. The two comparisons use the ambient density and
    the Jacobian of the chart at its centre. *)
Theorem aer_inward_fixed_average :
  exists d e B0 : R, [ /\ 0 < d, 0 < e, 0 < B0 &
    forall r a, 0 < r <= d -> a*r^+m = 1 ->
      enter r -> far r -> height r e ->
      exists (g : Y -> R) (b0 : R),
        test r g /\ (forall y, S y -> g y <> 0 -> s y <= (r/2)^+2) /\
        (forall y, S y -> `|g y| <= B0*a) /\
        int nu g b0 /\ ref g 1 /\ `|b0-Q| <= 1/4 ].
Proof.
have [e [B0 [range bp compare]]] := @aer_inward_average_constants R m Q q1.
have [d [dp low]] := @aer_inward_projection_balls R m n S W A phi psi chart C M
  cm dc dm U s rho u dist normal origin k Q tube V0 integral.1 density e range.
have [h [hp high]] := @aer_inward_reference_balls R m n S W A phi psi chart C M
  cm dc dm U s rho u dist normal origin ow e range.
exists (Num.min d h),e,B0; split=> //.
- by rewrite lt_min dp hp.
- exact (andP range).1.
move=> r a /andP[rp le] one local far0 height0.
rewrite le_min in le; move/andP: le=> [rd rh].
have [mn [mm [bn [bm [fn [fm ae]]]]]] := aer_inward_patch_measures.
have [xl xh] := low r (andb_true_intro (conj rp rd)) height0.
have [yl yh] := high r (andb_true_intro (conj rp rh)).
have rule := @aer_inward_fixed_integral R m n S W A K phi psi chart ck ka f df M0 r e
  profile rp range local.
have [x [ix /andP[lo0 hi0]]] := rule nu mn bn fn.
have [y [iy /andP[lo1 hi1]]] := rule Ha mm bm fm.
have num := le_trans xl lo0; have den := le_trans yl lo1.
have cap := le_trans hi0 xh; have top := le_trans hi1 yh.
rewrite lee_fin in num den cap top.
have [yp scale near] := compare r a x y rp one (andb_true_intro (conj num cap))
  (andb_true_intro (conj den top)).
pose g := back (fixed r e).
pose v := fun q => (1/y)*g q.
have [cg active] := @aer_inward_fixed_region R m n S W A K phi psi chart ka f df M0
  r e profile rp range local U s rho u dist normal far0.
exists v,(x/y); split; first exact (@aer_inward_continuous_scale R Y S s r (1/y) g cg).
split.
- move=> q _ nz; apply: active=> eqn; by apply: nz; rewrite /v /g eqn mulr0.
split.
- move=> q _.
  have [/andP[gn hi] _ _] := @aer_inward_fixed_ambient R m n S W A K phi psi chart ka
    f df M0 r e profile rp range local q.
  have pos := divr_gt0 ltr01 yp.
  rewrite /v normrM (gtr0_norm pos) (ger0_norm gn).
  exact (le_trans (ler_piMr (ltW pos) hi) scale).
split.
- have src := real_total_integral_scale mn (1/y) ix.
  by rewrite [1/y*x]mulrC mulrA mulr1 in src.
split=> //.
have src := real_total_integral_scale mm (1/y) iy.
rewrite divfK ?gt_eqF // in src.
apply: (@real_subset_integral_total R Y Ha S v v 1%E (fun _ _ => erefl) _).2 src.
move=> q out; rewrite /v /g.
have miss : ~ area q.
  move=> [z kz eqn]; apply: out; rewrite -eqn.
  exact (norm_coordinate_backward_membership chart (@ka _ kz)).1.
by rewrite (aer_chart_lift_off _ _ miss) mulr0.
Qed.
End InwardAverage.
