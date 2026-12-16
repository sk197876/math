(** OpenAI (2026), Lemma 2.2, blueprint lt:curvedvariation.
    Stationarity of the lift and the integral on the base. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormDifferentialLocal NormDifferentialDirectional
  NormDifferentialFiniteCalculus GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness InnerProductUP InnerProductLaws InnerNorm HomInner
  EuclideanHomOperator FiniteCoordinates TangentConeUP NormalConeUP
  EuclideanSubmanifoldUP InnerMetric EuclideanAdjoint.
From Allard Require Import AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardHomInnerProduct AllardOrthogonalProjectors AllardGrassmann.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestSecondOperator HeightNearestIdentity
  HeightCurvatureSecondForm HeightProjectorPairings ShapeOperatorContraction.
From OpenAI2026aer Require Import NearestTube NearestDifferential TangentTensor
  OperatorCalculus TangentRegularity ShapeTrace LiftField LiftNormal
  TensorDerivative MeanField RelativeDerivative LiftCurvature TiltBlock
  ShapeInverse LiftBlocks LiftEstimate LiftPointwise.

From Federer Require Import MetricSubsetBackground MeasureUP MeasureIntegralUP
  SummableRealFunctionUP HausdorffMeasure MeasurePushforward.
From Allard Require Import AllardVarifolds AllardFirstVariation AllardLocalVarifolds
  AllardLocalFirstVariation AllardCompactnessStatement.
From OpenAI2026aer Require Import ProjectionMass BaseDivergence ChartLocal.
From OpenAI2026aer Require Import LocalStationarity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LiftStationarity.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation GO := (@euclidean_operator_norm_is_norm R n n).
Local Notation OJ := (@mk2_height_second_operator_norm R n).
Local Notation GJ := (@mk2_height_second_operator_norm_is_norm R n).
Local Notation swap := (@mk2_height_swap_linear R n).
Local Notation iota := (@coordinate_basis R n).
Local Notation basis := (@coordinate_basisP R n).
Local Notation X := (inner_metric_space hB).
Variable S : set X.
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Tan y := (norm_tangent_cone N S y).
Local Notation Nor y := (inner_normal_cone N B S y).
Variable U : set X.
Variable k : R.
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation hb := (inner_bilinear hB).
Hypothesis tube : @aer_nearest_tube R n m S U k.
Variables (Xi : E -> J) (f : E -> E).
Hypothesis tensor : @aer_reference_tensor R n m S Xi.
Local Notation surface := (aer_tube_manifold tube).
Local Notation lift := (@aer_lift R n S Xi f).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation base := (fun z : L => p (pos z)).
Local Notation IP := (hom_inner hB hB basis).
Variable V : set L -> \bar R.
Hypotheses (var : allard_local_varifold V)
  (stationary : @allard_local_total_first_variation R n m U V U = 0%E)
  (proper : @aer_proper_on_support R n m U V p S).
Variable K : set X.
Variable F : E -> H.
Hypotheses (ck : compact K) (ks : K `<=` S)
  (field : is_norm_class_one_field N N setT f F)
  (off : forall y, S y -> ~ K y -> f y = 0)
  (high : @is_euclidean_submanifold R n m 3 S).

(** Source for [aer_stationary_lift]: blueprint lt:curvedvariation,
    eq:lt:cv:stationary and eq:lt:cv:cutoff. *)
Theorem aer_stationary_lift :
  exists Y : E -> H, is_norm_class_one_field N N U lift Y /\
    is_measure_integral V
      (real_total_integrand (fun z => IP (Y (pos z)) (set_val (inc z).2))) 0%E.
Proof.
have cf := (@norm_class_firstP R E E N N GN GN setT f).2 (ex_intro _ F field).
have cl := @aer_lift_class R n m S U k tube Xi f high tensor cf.
have [Y smooth] := (@norm_class_firstP R E E N N GN GN U lift).1 cl.
exists Y; split=> //.
apply: (@aer_stationarity_over_compact R n m U V (aer_tube_open tube) var stationary
  p S K lift Y proper (aer_nearest_class_one tube).1 ck ks smooth).
move=> q uq out.
have sy := aer_tube_range tube uq.
rewrite /aer_lift (@off _ sy out).
have zero : @euclidean_adjoint R n 0 = 0 := lin0 (@euclidean_adjoint_linear R n).
by rewrite (lin0 (hom_linear _)) zero hom_zeroE subrr.
Qed.
End LiftStationarity.
