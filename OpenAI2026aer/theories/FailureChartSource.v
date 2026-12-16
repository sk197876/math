(** OpenAI (2026), Lemma 7.2. The two disks with common constants *)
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
From Federer Require Import FiniteIndependence FiniteSpans OrthonormalFamilies OrthonormalisationUP
  OrthogonalBasisCriteria EuclideanStiefelInnerSplitting FrameImageSpan PositiveGramSchmidtUP
  PositiveGramSchmidt PositiveGramSchmidtSmooth EuclideanFrameAssemblySmooth.
From OpenAI2026aer Require Import GluedJet.
From MK2 Require Import ComparisonAdaptedProjections.
From Menne2012 Require Import ProjectionPairGeometry.
From Federer Require Import LipschitzUP TangentConeUP InnerNormInequalities.
From MK2 Require Import HeightNearestSecondOperator.
From OpenAI2026aer Require Import GluedSecondForm.
From Federer Require Import NormalConeUP InnerProductLaws.
From Federer Require Import ProductInnerDifferential.
From OpenAI2026aer Require Import InwardAffine InwardHigher FailureJetBounds FailureTaylor FailureSlope.
From OpenAI2026aer Require Import FailureFrameControl FailureNormalLift FailureNormalFrame
  InwardSignedCentre InwardGaugeEstimate.
From OpenAI2026aer Require Import FailureGraphChange FailureRestriction FailureDistortion
  FailureChartRoom FailureChartData FailureGraphHigher FailureNormalGauge FailureSlopeChange ContactInterior.
From Federer Require Import EuclideanClosedBallCompact.
From OpenAI2026aer Require Import GluedMinimal FailureChartUniform FailureGraphPatch FailureGraphUniform.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [aer_failure_chart_margins]: blueprint ce:failed.
    Compare the margins left by the two nested disks. *)
Lemma aer_failure_chart_margins (R : realType) (r C e : R) :
    C < r/2 -> C <= 1/1024 -> 0 < e -> e <= 1/100 ->
    [ /\ 2*C < r, C <= 1/100, e <= 1/16, 79*e < 80*e &
      72*e <= 79*e /\ 72*e+1/100 <= 1 ].
Proof. by move=> cr c1 ep et; split; try split; lra. Qed.

Section FailureChartSource.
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
Local Notation B d := (@euclidean_inner_product R d).
Local Notation ad := (@euclidean_rectangular_adjoint R m l).
Local Notation push L := (j + hom_comp i L).
Local Notation Z := (Hom (E l) (E n)).

Local Notation A y r := (@metric_open_ball R (X m) y r).
Local Notation ball y r := (@metric_closed_ball R (X m) y r).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Local Notation chart := (@aer_failure_chart_data R m l p q).
Local Notation patch := (@aer_failure_graph_patch R m l p q).

(** Source for [aer_failure_chart_source]: blueprint ce:failed,
    eq:ce:physicalparameters. Use the same curvature constant
    on the large tube and on the chart for the signed tests.
    The two restrictions use one set of graph derivatives. *)
Theorem aer_failure_chart_source :
    exists r d K, [ /\ 0 < r, 0 < d, 1 <= K &
    forall (f : E m -> E l) y ell k h C,
      N m y <= 1/100 -> 0 < ell <= 1/100 -> 73* ell < d ->
      K <= k -> 2* k* ell <= 1 -> (4 <= h)%N ->
      0 <= C -> C < r -> C <= 1/1024 ->
      jet (A y (80* ell)) f h 1 C -> minimal (A y (80* ell)) f ->
      patch f y ell h k /\ exists P0 G0, chart f y ell P0 G0 k ].
Proof.
have [r0 [k0 [p0 h0 big]]] := @aer_failure_graph_uniform R m l T p q frame.
have [r1 [d [k1 [p1 dp h1 small]]]] := @aer_failure_chart_uniform R m l T p q frame.
pose r := Num.min (r0/2) r1.
pose K := Num.max k0 k1.
have rp : 0 < r by rewrite /r lt_min p1 divr_gt0.
have hk : 1 <= K by rewrite /K le_max h0.
exists r,d,K; split=> // f y ell k h C room /andP[ep et] ed.
rewrite /K ge_max=> /andP[lk mk] thin hp cn.
rewrite /r lt_min=> /andP[cr0 cr1] tiny jf mf.
pose B := A y (80* ell).
pose D0 := A y (72* ell).
have cv := @aer_failure_ball_convex R m y (80* ell).
have [c0 c1 local0 gap [extra last]] := aer_failure_chart_margins cr0 tiny ep et.
have sub : ball y (79* ell) `<=` B.
  by move=> x hx; exact (le_lt_trans hx gap).
split.
- exact (big B f y ell h C k cv (leq_trans (leqnSn 3) hp) cn c0 tiny lk
    ep local0 thin sub jf mf).
have [L [M [D [fld zero]]]] := mf.
have db : D0 `<=` B.
  by move=> x hx; exact (sub _ (le_trans (ltW hx) extra)).
have [jg fields0 _] := @aer_failure_restriction R m l T p q frame B D0 f L M D h C
  (@metric_open_ball_open R (X m) y (72* ell)) db jf fld zero.
have unit x (hx : D0 x) : N m x <= 1.
  have le := inner_norm_triangle (IP m) (x-y) y; rewrite subrK in le.
  move: hx; rewrite /D0 /metric_open_ball /= (metric_sym (y : X m)) inner_metric_distanceE=> hx.
  exact (le_trans le (le_trans (lerD (ltW hx) room) last)).
exact (small f L M D y ell h C k ep ed hp cn cr1 c1 mk unit jg fields0).
Qed.
End FailureChartSource.
