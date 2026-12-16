(** OpenAI (2026), Lemma 7.2. Uniform choice of the cylinder and projection *)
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
  FailureGraphTube FailureGraphPatch.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureGraphUniform.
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
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation patch := (@aer_failure_graph_patch R m l p q).
Local Notation disk y r := (@metric_open_ball R (X m) y r).
Local Notation ball y r := (@metric_closed_ball R (X m) y r).

(** Source for [aer_failure_graph_uniform]: blueprint ce:failed,
    eq:ce:physicalparameters. Apply the estimates at unit
    derivative scale after the initial dilation. The curvature
    bound may be increased before choosing the fitting radius. *)
Theorem aer_failure_graph_uniform :
    exists r k, [ /\ 0 < r, 1 <= k &
    forall (A : set (X m)) f y ell d C b,
      is_inner_convex A -> (3 <= d)%N ->
      0 <= C -> 2* C < r -> C <= 1/1024 ->
      k <= b -> 0 < ell -> ell <= 1/16 -> 2* b* ell <= 1 ->
      ball y (79* ell) `<=` A -> jet A f d 1 C -> minimal A f ->
      patch f y ell d b ].
Proof.
have [r [k [rp k1 bounds]]] := @aer_failure_graph_curvature R m l T p q frame.
exists r,k; split=> // A f y ell d C b cv d3 cn cr small kb ep tiny thin sub jf
  [L [M [D [fld zero]]]].
pose B := disk y (79* ell).
have ob := @metric_open_ball_open R (X m) y (79* ell).
have ba : B `<=` A by move=> x bx; exact (sub _ (ltW bx)).
have convex := @aer_failure_ball_convex R m y (79* ell).
have [jg fields0 min0] := @aer_failure_restriction R m l T p q frame A B f L M D d C
  ob ba jf fld zero.
have [_ _ df dm _] := fields0.
pose g := @aer_glued_graph R m l p q 0 f.
pose S := (g @` B : set (X n)).
have cf := norm_class_lower (leq_trans (leqnSn 2) d3) jg.1.
have high := @aer_glued_graph_manifold R m l T p q 0 frame f B d ob jg.1
  (leq_trans (erefl true : (1 <= 3)%N) d3) convex.
have low := @aer_glued_graph_manifold R m l T p q 0 frame f B 2 ob cf isT convex.
have [Xi tensor] := @aer_reference_tensor_exists R n m S low.
have [mean der] := @aer_failure_form_minimal R m l T p q frame B f ob convex cf
  L M df dm Xi tensor min0.
have [form bd] := bounds B f L M D d C ob convex d3 cn cr jg fields0 Xi tensor.
have kn := le_trans ler01 k1.
have kb0 : (k%:E <= b%:E)%E by rewrite lee_fin.
have [tube lip lower ck sup] := @aer_failure_graph_tube R m l T p q frame
  A f d C L M D cv d3 cn jf fld y ell ep small sub b (le_trans kn kb) tiny thin low
  (fun z sz U local => le_trans (form _ sz _ local) kb0).
exact (@aer_failure_graph_patch_make R m l p q f y ell d b k Xi kn kb high tensor
  bd mean der tube lip lower ck sup).
Qed.
End FailureGraphUniform.
