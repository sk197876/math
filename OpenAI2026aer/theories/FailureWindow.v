(** OpenAI (2026), Lemma 7.2. Open and closed cylinders about the fitting point *)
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
From OpenAI2026aer Require Import InitialCylinder.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureWindow.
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
Variables (y : X m) (z : X l).
Local Notation ob d := (@metric_open_ball R (X d)).
Local Notation cb d := (@metric_closed_ball R (X d)).

(** Source for [aer_failure_window]: blueprint ce:failed.
    The vertical centre is fixed throughout the cylinder. *)
Definition aer_failure_window (r h : R) : set (X n) :=
  (p @^-1` ob m y r) `&` (q @^-1` ob l z h).

(** Source for [aer_failure_carrier]: blueprint ce:failed.
    We retain the closed cylinder when returning to the
    original coordinates. *)
Definition aer_failure_carrier (r h : R) : set (X n) :=
  (p @^-1` cb m y r) `&` (q @^-1` cb l z h).

(** Source for [aer_failure_window_open]: blueprint ce:failed. *)
Lemma aer_failure_window_open r h : open (aer_failure_window r h).
Proof.
have pre d (F : Hom (E n) (E d)) b t : open (F @^-1` ob d b t : set (X n)).
  have cf := @inner_bounded_linear_continuous R (E n) (E d) _ _ (IP n) (IP d) F
    (@current_euclidean_linear_bounded R n d F).
  apply: (@open_comp (X n) (X d) F (ob d b t)).
  - by move=> x _; exact: cf.
  exact (@metric_open_ball_open R (X d) b t).
exact (openI (pre _ p y r) (pre _ q z h)).
Qed.

(** Source for [aer_failure_carrier_compact]: blueprint ce:failed.
    Decompose the distance from the centre into its two
    orthogonal components. *)
Lemma aer_failure_carrier_compact r h : compact (aer_failure_carrier r h).
Proof.
have pre d (F : Hom (E n) (E d)) b t : closed (F @^-1` cb d b t : set (X n)).
  have cf := @inner_bounded_linear_continuous R (E n) (E d) _ _ (IP n) (IP d) F
    (@current_euclidean_linear_bounded R n d F).
  have op0 := @open_comp (X n) (X d) F (~` cb d b t)
    (fun x _ => cf x) (closed_openC (@metric_closed_ball_closed R (X d) b t)).
  have op1 : open (~` (F @^-1` cb d b t : set (X n))) := op0.
  by have cl := open_closedC op1; rewrite setCK in cl.
pose a := (j y+i z : X n).
apply: (subclosed_compact (closedI (pre _ p y r) (pre _ q z h))
  (@euclidean_closed_metric_ball_compact R n a (r+h))).
move=> x [bx bz].
have [_ [_ [_ [_ [pj [qi [pi [qj _]]]]]]]] := mk2_9_2_comparison_frame frame.
have le := @aer_horizontal_distance R m l a p q T (mk2_8_2_projections_menne frame) x.
rewrite /a !(linB (hom_linear _)) !(linD (hom_linear _)) pj pi qj qi addr0 add0r in le.
move: bx bz; rewrite /metric_closed_ball /= (metric_sym y) (metric_sym z)
  (metric_sym a) !inner_metric_distanceE=> bx bz.
exact (le_trans le (lerD bx bz)).
Qed.

(** Source for [aer_failure_windowE]: blueprint ce:failed. *)
Lemma aer_failure_windowE r h x :
    aer_failure_window r h x <-> N m (p x-y) < r /\ N l (q x-z) < h.
Proof.
by rewrite /aer_failure_window /setI /preimage /metric_open_ball /=
  (metric_sym y) (metric_sym z) !inner_metric_distanceE.
Qed.

(** Source for [aer_failure_carrierE]: blueprint ce:failed. *)
Lemma aer_failure_carrierE r h x :
    aer_failure_carrier r h x <-> N m (p x-y) <= r /\ N l (q x-z) <= h.
Proof.
by rewrite /aer_failure_carrier /setI /preimage /metric_closed_ball /=
  (metric_sym y) (metric_sym z) !inner_metric_distanceE.
Qed.
End FailureWindow.
