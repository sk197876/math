(** OpenAI (2026), Lemma 7.2. Choice of coordinates on the inner disk *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [aer_failure_chart_slope]: blueprint ce:failed.
    Use the same slope bound in the metric and frame estimates. *)
Lemma aer_failure_chart_slope (R : realType) (C : R) :
    C <= 1/100 -> C <= 1/8 /\ C <= 1.
Proof. by move=> le; split; lra. Qed.

Section FailureChartUniform.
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

Local Notation A y ell := (@metric_open_ball R (X m) y (72* ell)).
Local Notation g f := (@aer_glued_graph R m l p q 0 f).
Local Notation hor := (fun z : X n => (p (z-0) : X m)).
Local Notation data := (@aer_failure_chart_data R m l p q).

(** Source for [aer_failure_chart_uniform]: blueprint ce:failed,
    eq:st:centre and eq:sx:signed:ball. Choose all frame and
    chart constants before the fitting ball. The signed
    estimate will be used at order four. *)
Theorem aer_failure_chart_uniform :
    exists r d K, [ /\ 0 < r, 0 < d, 1 <= K &
    forall (f : E m -> E l) L M D y ell J0 C k,
      0 < ell -> 73* ell < d -> (4 <= J0)%N ->
      0 <= C -> C < r -> C <= 1/100 -> K <= k ->
      (forall x, A y ell x -> N m x <= 1) ->
      jet (A y ell) f J0 1 C -> fields (A y ell) f L M D ->
      exists P0 G0, data f y ell P0 G0 k ].
Proof.
have [r [d [K0 [rp dp k0 gauge]]]] := @aer_failure_normal_gauge R m l T p q frame.
have [K1 [k1 higher]] := @aer_failure_graph_higher R m l T p q frame.
pose K := Num.max 2 (Num.max K0 K1).
have a0 : K0 <= K by rewrite /K !le_max lexx orbT.
have a1 : K1 <= K by rewrite /K !le_max lexx !orbT.
have a2 : 2 <= K by rewrite /K le_max lexx.
have kp := le_trans k0 a0.
exists r,d,K; split=> // f L M D y ell J0 C k ep size j4 cn cr c1 kk unit jf field.
pose A0 := A y ell.
pose S := (g f @` A0 : set (X n)).
pose W := (hor @^-1` A0).
have oa := @metric_open_ball_open R (X m) y (72* ell).
have cv := @aer_failure_ball_convex R m y (72* ell).
have ay : A0 y by rewrite /A0 /metric_open_ball /= mdistxx mulr_gt0.
have j3 := leq_trans (leqnSn 3) j4.
have cf := norm_class_lower (leq_trans (leqnSn 2) j3) jf.1.
have [_ _ df _ _] := field.
have [le _ _ _] := @aer_failure_jet_bounds R (E m) (E l) (N m) (N l) (GN m) (GN l)
  (ON m l) OJ (GO m l) GJ (op m l) oj A0 f J0 C L M D j3 cn jf field y ay.
have [c8 small] := aer_failure_chart_slope c1.
have [tan [P0 [G0 [change iso]]]] := @aer_failure_graph_change R m l T p q frame
  A0 f L oa cv cf df y ay (le_trans le c8).
have [low high] := @aer_failure_distortion R m l T p q frame (L y) P0 G0
  (le_trans le c1) change iso.
pose a := aer_inward_affine y P0.
pose U := (a @^-1` A0 : set (X m)).
have [base sub rad room] := @aer_failure_parameter_room R m y ell P0 G0 change low high ep.
have slope := @aer_failure_slope_change R m l A0 f J0 C L M D cv j3 cn jf field
  y P0 G0 change r base cr c8.
have chart := @aer_glued_graph_chart R m l T p q 0 frame f A0 2 oa cf.
have sys := @aer_inward_coordinate_system R (E m) (E n) (N m) (N n)
  (GN m) (GN n) y P0 G0 change A0 (g f) W hor S 2 chart.
have ow : open W.
  apply/(inner_norm_openP (IP n) W).2; rewrite openE=> z wz.
  exact ((norm_domain_interior_neighbourhood (GN n) W z).1
    (norm_class_continuous (norm_coordinate_class_forward chart) wz).1).
have reg := @aer_glued_graph_chart R m l T p q 0 frame f A0 4 oa (norm_class_lower j4 jf.1).
have smooth := @aer_inward_preimage_class R (E m) (E n) (N m) (N n) (GN m) (GN n)
  y P0 G0 change A0 (g f) 4 (norm_coordinate_class_backward reg).
exists P0,G0; constructor=> //.
- exact (@aer_failure_parameter_open R m y ell P0).
- apply/seteqP; split.
  + by move=> _ [x ux <-]; exists (a x).
  move=> _ [z az <-]; exists (aer_inward_inverse y G0 z).
  + by rewrite /preimage /= (aer_inward_inverseK y change).
  by rewrite (aer_inward_inverseK y change).
- split=> //; exact (@euclidean_closed_metric_ball_compact R m 0 (70* ell)).
- exact (higher A0 f J0 C y P0 G0 k unit j4 cn small
    (le_trans a1 kk) jf change).
- apply: (@aer_failure_affine_reference R m l T p q frame A0 f L df
    y P0 G0 k change iso (le_trans a2 kk))=> x ux.
  have [_ _ _ near] := slope; have [bound _ _] := near _ ux; exact bound.
apply: (gauge U _ _ S (fun x => g f (a x)) k base slope _ _ (le_trans a0 kk)).
- by move=> x ux; exact (tan _ ux).
by move=> x ux; exact (lt_trans (rad _ ux) size).
Qed.
End FailureChartUniform.
