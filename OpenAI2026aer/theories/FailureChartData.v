(** OpenAI (2026), Lemma 7.2. Coordinates for the signed estimate *)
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
  FailureChartRoom FailureGraphHigher FailureNormalGauge FailureSlopeChange ContactInterior.
From Federer Require Import EuclideanClosedBallCompact.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureChartData.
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
Variables (f : E m -> E l) (y : X m) (ell : R).
Local Notation A := (@metric_open_ball R (X m) y (72* ell)).
Local Notation g := (@aer_glued_graph R m l p q 0 f).
Local Notation S := (g @` A : set (X n)).
Local Notation hor := (fun z : X n => (p (z-0) : X m)).
Local Notation W := (hor @^-1` A).
Local Notation K := (@metric_closed_ball R (X m) 0 (70* ell)).
Local Notation change := (@aer_inward_change R (E m) (N m)).
Local Notation cls := (@aer_inward_derivatives R (E m) (E n) (N m) (N n) (GN m) (GN n)).
Local Notation T0 := (@aer_inward_affine R (E m) y).
Local Notation T1 := (@aer_inward_inverse R (E m) y).
Local Notation chi G0 := (fun z : X n => T1 G0 (hor z)).
Local Notation psi P0 := (fun x : X m => g (T0 P0 x)).
Local Notation dom P0 := (T0 P0 @^-1` A : set (X m)).

(** Source for [aer_failure_chart_data]: blueprint ce:failed,
    eq:st:centre and eq:sx:signed:ball. Use the same coordinates
    and the same compact set for every signed test in the disk. *)
Record aer_failure_chart_data (P0 G0 : Hom (E m) (E m)) (k : R) : Prop := {
  aer_failure_chart_change : change P0 G0;
  aer_failure_chart_lower : forall x, N m (P0 x) <= N m x;
  aer_failure_chart_upper : forall x, N m (G0 x) <= (101/100)* N m x;
  aer_failure_chart_room : forall x, N m (x-y) <= 66* ell -> N m (T1 G0 x) <= 67* ell;
  aer_failure_chart_system : is_norm_coordinate_system (GN n) (GN m) S W (dom P0)
    (chi G0) (psi P0) 2%N;
  aer_failure_chart_open : open W;
  aer_failure_chart_parameters : open (dom P0) /\ is_inner_convex (dom P0);
  aer_failure_chart_range : (psi P0 @` dom P0 : set (X n)) = S;
  aer_failure_chart_compact : compact K /\ K `<=` dom P0;
  aer_failure_chart_class : norm_class (GN m) (GN n) (dom P0) (psi P0) 4%N;
  aer_failure_chart_derivatives : cls (dom P0) (psi P0) 4%N k;
  aer_failure_chart_reference : @aer_contact_interior_reference R n m (dom P0) (psi P0) k;
  aer_failure_chart_normal : @aer_inward_normal_gauge R n m S (dom P0) (psi P0) 4 k
}.
End FailureChartData.
