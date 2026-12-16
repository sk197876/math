(** OpenAI (2026), Lemma 7.2. The derivatives of the reparametrised graph *)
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
From OpenAI2026aer Require Import FailureLinearJet FailurePostJet FailurePreJet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureGraphHigher.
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

Local Notation gj := (@aer_glued_jet R (E m) (E n) (N m) (N n) (GN m) (GN n)).
Local Notation cls := (@aer_inward_derivatives R (E m) (E n) (N m) (N n) (GN m) (GN n)).

(** Source for [aer_failure_graph_higher]: blueprint ce:failed,
    eq:st:centre and eq:sx:signed:derivatives. The bound
    includes all changes of parameter of the prescribed
    distortion. The horizontal disk stays in the unit ball. *)
Theorem aer_failure_graph_higher :
    exists K, 1 <= K /\ forall (A : set (X m)) f d C y
      (P0 G0 : Hom (E m) (E m)) k,
    (forall x, A x -> N m x <= 1) ->
    (4 <= d)%N -> 0 <= C -> C <= 1 -> K <= k -> jet A f d 1 C ->
    @aer_inward_change R (E m) (N m) P0 G0 ->
    let T0 := aer_inward_affine y P0 in
    let U := (T0 @^-1` A) in
    let g := @aer_glued_graph R m l p q 0 f in
    cls U (fun x => g (T0 x)) 4 k.
Proof.
have [M0 [big horiz]] := @aer_failure_linear_jet R (E m) (E n) (N m) (N n)
  (GN m) (GN n) m (e m) (he m) j 4.
pose K := (M0+1)*(6/5)^+4.
have kp : 1 <= K.
  have one : 1 <= ((6/5:R)^+4) by apply: exprn_ege1; lra.
  by apply: le_trans one _; rewrite /K; apply: ler_peMl; lra.
exists K; split=> // A f d C y P0 G0 k into d4 cn c1 large jf change T0 U g.
have ins x (ax : A x) := (norm_class_continuous jf.1 ax).1.
have low : jet A f 4 1 C.
  split; first exact (norm_class_lower d4 jf.1).
  by move=> i0 i4; exact (jf.2 _ (leq_trans i4 d4)).
have [_ [orth _]] := mk2_9_2_comparison_frame frame.
have iso := orthogonal_map_norm (IP l) (IP n) orth.
have vert := @aer_failure_post_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)
  (E n) (N n) (GN n) i A f 4 C iso low.
have total := aer_glued_jet_add (horiz A ins into) vert.
have coeff : 0 <= M0+C by lra.
have combined : gj A g 4 1 (M0+C).
  apply: aer_glued_jet_eq total _=> x _; by rewrite /g /aer_glued_graph addr0.
have price := @aer_inward_preimage_class R (E m) (E n) (N m) (N n)
  (GN m) (GN n) y P0 G0 change A g 4 combined.1.
apply: (@aer_failure_pre_jet R (E m) (E n) (N m) (N n) (GN m) (GN n)
  A g y P0 U 4 (M0+C) k (aer_inward_stretch change) (fun _ hx => hx)
  combined price coeff (le_trans kp large)).
apply: le_trans _ large.
by rewrite /K; apply: ler_wpM2r; [apply: exprn_ge0; lra|rewrite lerD2l].
Qed.
End FailureGraphHigher.
