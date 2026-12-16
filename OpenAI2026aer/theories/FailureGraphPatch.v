(** OpenAI (2026), Lemma 7.2. The projection on a cylinder about a minimal graph *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness FiniteCoordinates OrthogonalMaps EuclideanRectangularAdjoint
  NormCoordinateSystemUP NormDifferentialUP NormClassOneUP SubmanifoldChartsUP SubmanifoldEquivalences
  RealNormUP NormMetric NormRegularity NormRegularityOperations NormRegularityLinearMaps NormBoundedLinearTopology
  NormLinearIsometryInverse NormFiniteLinearBound NormOpenDomainLaws NormSectionShearUP NormSectionShear
  EuclideanSubmanifoldUP FiniteInnerSmoothSubmanifoldUP SmoothDiffeomorphismPlaneSection
  InnerNormTopologyAdapters NormOpenPreimage NormClassZeroTopology NormDifferentialArithmetic
  CurrentMapDifferential EuclideanHomInnerCharts.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import AdjointLaws AdjointUP InnerProductUP
  NormDifferentialLocal NormDifferentialFiniteCalculus NormDifferentialLinear.

From Federer Require Import InnerConvex SubmanifoldCoordinateParametrisation
  SubmanifoldParametrisationStraightening NormCoordinateTangent.
From Allard Require Import AllardFiniteTangentProjector.
From Federer Require Import EuclideanHomOperator EuclideanHomRegularity ContinuousOperatorUP
  NormOperatorNormUP HomSpaceNormTopology LinearBasis HomInner HomSpaceTopology.
From Allard Require Import AllardHomInnerProduct AllardProjectionFormula AllardProjectionSmooth.
From OpenAI2026aer Require Import GluedOperator GluedProduct GluedJetPair
  GluedJetSubstitution OperatorCalculus.
From Federer Require Import NormRegularityFiniteSum.
From OpenAI2026aer Require Import GluedProjection.
From OpenAI2026aer Require Import GluedGraphCoordinates GluedGraphTangent GluedMean.
From Federer Require Import NormDifferentialChain NormDifferentialDirectional
  CriticalRelativeDifferentialLaws RelativeClassUP.
From Allard Require Import AllardFiniteSecondFundamentalForm.
From OpenAI2026aer Require Import GluedTangentProjection TangentRegularity
  TangentTensor TensorTrace MeanField.
From Federer Require Import NormDifferentialConvexBound NormDifferentialSubtraction
  InnerClosedBallConvex CoveringFamilyUP MetricClosedBalls.
From OpenAI2026aer Require Import GluedJet FailureJetBounds.
From MK2 Require Import ComparisonAdaptedProjections.
From Menne2012 Require Import ProjectionPairGeometry.
From Federer Require Import LipschitzUP TangentConeUP InnerNormInequalities.
From Federer Require Import WhitneyNearestCenters InnerNearestUP NormalConeUP
  MetricLipschitzCompactImage.
From Federer1959 Require Import NearestPointDisplacements NearestPointContinuity NearestPointNormal.
From OpenAI2026aer Require Import ContactNearest GluedNearestPoint.
From Federer Require Import EuclideanClosedBallCompact InnerCartesianContinuousMaps
  CurrentEuclideanLinearSmooth InnerNormedTopology MetricClosedBalls.
From OpenAI2026aer Require Import InitialCylinder FailureWindow FailureTaylor.
From MK2 Require Import ShapeOperatorContraction.
From Federer Require Import NormLinearDomainLaws.
From OpenAI2026aer Require Import NearestTube FailureWindowBounds FailureDiskProjection.
From MK2 Require Import HeightNearestSecondOperator.
From OpenAI2026aer Require Import GluedMinimal GluedSecondForm RelativeDerivative
  LiftCurvature FailureFormMinimal FailureRestriction FailureGraphCurvature
  FailureGraphTube.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureGraphPatch.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation G := (projection_grassmann R n m).
Variables (T : G) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Hypothesis frame : mk2_8_2_projections T p q.
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation H := (Hom (E m) (E l)).
Local Notation J := (Hom (E m) H).
Local Notation P := [the lmodType R of (H* J)%type].
Local Notation ON d s := (@euclidean_operator_norm R d s).
Local Notation GO d s := (@euclidean_operator_norm_is_norm R d s).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Local Notation he d := (@coordinate_basisP R d).
Local Notation e d := (@coordinate_basis R d).
Local Notation GH d s := (inner_norm_real_norm (@euclidean_hom_inner_productP R d s)).
Local Notation OJ := (@aer_glued_operator_norm R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation GJ := (@aer_glued_operator_metric R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation oj := (@aer_glued_operator_laws R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation NP := (@aer_glued_product_norm R H J (ON m l) OJ).
Local Notation GP := (@aer_glued_product_metric R H J (ON m l) OJ (GO m l) GJ).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation fields := (@aer_glued_fields R (E m) (E l) (N m) (N l) (GN m)
  (ON m l) OJ (GO m l) GJ).
Variables (f : E m -> E l).
Local Notation g := (@aer_glued_graph R m l p q 0 f).
Variables (y : X m) (ell : R).
Local Notation big := (@metric_closed_ball R (X m) y (79* ell)).
Local Notation disk := (@metric_open_ball R (X m) y (79* ell)).
Local Notation hor := (fun x : X n => p (x-0)).
Local Notation vert := (fun x : X n => q (x-0)).
Local Notation gap := (fun x : X n => N l (vert x-f (hor x))).
Local Notation U1 := (@aer_failure_window R m l p q y (f y) (76* ell) (ell/2)).
Local Notation K := (@aer_failure_carrier R m l p q y (f y) (74* ell) (ell/4)).
Local Notation W := ((fun x : X n => (p x : X m)) @^-1`
  (@metric_open_ball R (X m) y (72* ell)) : set (X n)).
Local Notation S := (g @` disk : set (X n)).
Local Notation P0 := (@federer1959_nearest_point R n (closure S)).
Local Notation V := (Hom (E n) (E n)).
Local Notation Y := (Hom (E n) V).

(** Source for [aer_failure_graph_patch]: blueprint ce:failed.
    Use the larger graph for the two entries and for the
    compact carrier. For the signed estimate restrict this
    tube over a smaller open disk. *)
Record aer_failure_graph_patch (d : nat) (b : R) : Prop := {
  aer_failure_patch_manifold : @is_euclidean_submanifold R n m d S;
  aer_failure_patch_nearest : @aer_nearest_tube R n m S U1 b;
  aer_failure_patch_lipschitz : @is_metric_lipschitz_bound R (X n) (X n) U1 P0 64;
  aer_failure_patch_gap : forall x, U1 x -> N n (x-P0 x) <= gap x;
  aer_failure_patch_compact : compact K /\ K `<=` U1;
  aer_failure_patch_support : forall x, U1 x -> W (P0 x) -> gap x <= ell/8 -> K x;
  aer_failure_patch_tensor : exists Xi : E n -> Y,
    [ /\ @aer_reference_tensor R n m S Xi,
      @aer_tensor_derivative_bound R n S b Xi,
      (forall z, S z -> aer_mean_field Xi z = 0) &
      @aer_tangential_derivative R n m S (aer_mean_field Xi) (fun _ => 0) ]
}.

(** Source for [aer_failure_graph_patch_make]: blueprint ce:failed.
    Choose the curvature bound before fixing the graph. The
    radius of the disk depends only on the final bound. *)
Lemma aer_failure_graph_patch_make (d : nat) (b b0 : R) (Xi : E n -> Y) :
    0 <= b0 -> b0 <= b ->
    @is_euclidean_submanifold R n m d S ->
    @aer_reference_tensor R n m S Xi ->
    @aer_tensor_derivative_bound R n S b0 Xi ->
    (forall z, S z -> aer_mean_field Xi z = 0) ->
    @aer_tangential_derivative R n m S (aer_mean_field Xi) (fun _ => 0) ->
    @aer_nearest_tube R n m S U1 b ->
    @is_metric_lipschitz_bound R (X n) (X n) U1 P0 64 ->
    (forall x, U1 x -> N n (x-P0 x) <= gap x) ->
    (compact K /\ K `<=` U1) ->
    (forall x, U1 x -> W (P0 x) -> gap x <= ell/8 -> K x) ->
    aer_failure_graph_patch d b.
Proof.
move=> bn le high tensor bd mean der tube lip lower ck sup.
constructor=> //; exists Xi; split=> //.
move=> U B z L sz agree dif u tu v w.
have price := bd U B z L sz agree dif u tu v w.
apply: le_trans price _.
apply: (ler_wpM2r (inner_norm_nonnegative (IP n) w)).
apply: (ler_wpM2r (inner_norm_nonnegative (IP n) v)).
apply: (ler_wpM2r (inner_norm_nonnegative (IP n) u)).
by rewrite !expr2; exact (ler_pM bn bn le le).
Qed.
End FailureGraphPatch.
