(** OpenAI (2026), Lemma 7.2. The trace of the graph tensor *)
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
From OpenAI2026aer Require Import GluedJet.
From MK2 Require Import ComparisonAdaptedProjections.
From Menne2012 Require Import ProjectionPairGeometry.
From Federer Require Import LipschitzUP TangentConeUP InnerNormInequalities.
From MK2 Require Import HeightNearestSecondOperator.
From OpenAI2026aer Require Import GluedSecondForm TensorDerivative.
From MK2 Require Import ShapeOperatorContraction.
From Federer Require Import ProductInnerDifferential.
From OpenAI2026aer Require Import GluedMinimal RelativeDerivative.
From Federer Require Import NormLinearDomainLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureFormMinimal.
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
Local Notation Q := (@aer_glued_projection R m l T p q frame).
Local Notation h z := (hom_comp p (Q z)).
Local Notation a z := (hom_comp (hom_of_linear (linear_id (E n))-Q z) i).
Local Notation V := (Hom (E n) (E n)).
Local Notation Y := (Hom (E n) V).
Local Notation OY := (@mk2_height_second_operator_norm R n).
Local Notation GY := (@mk2_height_second_operator_norm_is_norm R n).
Variables (A : set (X m)) (f : E m -> E l).
Local Notation g := (@aer_glued_graph R m l p q 0 f).
Local Notation S := (g @` A : set (X n)).
Hypotheses (oa : open A) (convex : is_inner_convex A)
  (cf : norm_class (GN m) (GN l) A f 2%N).
Local Notation chart := (@aer_glued_graph_chart R m l T p q 0 frame f A 2 oa cf).
Local Notation high := (@aer_glued_graph_manifold R m l T p q 0 frame f A 2 oa cf isT convex).
Variables (F : E m -> H) (M : E m -> J).
Hypotheses (df : forall x, A x -> has_norm_differential (N m) (N l) A f x (F x))
  (dm : forall x, A x -> has_norm_differential (N m) (ON m l) A F x (M x)).
Local Notation pair := (fun x => (F x,M x)).
Variables (Xi : E n -> Y).
Hypothesis tensor : @aer_reference_tensor R n m S Xi.

(** Source for [aer_failure_form_minimal]: blueprint ce:failed.
    The zero trace on the graph has the constant zero
    extension. Hence its tangential derivative vanishes. *)
Theorem aer_failure_form_minimal :
    (forall x, A x -> @aer_glued_mean R m l T p q frame (pair x) = 0) ->
    (forall y, S y -> aer_mean_field Xi y = 0) /\
    @aer_tangential_derivative R n m S (aer_mean_field Xi) (fun _ => 0).
Proof.
move=> minimal.
have zero y (sy : S y) : aer_mean_field Xi y = 0.
  move: sy=> [x ax <-].
  by rewrite (@aer_glued_mean_identity R m l T p q frame 0 A f oa convex cf
    F M df dm Xi tensor x ax); exact (minimal _ ax).
split=> // W0 h y B sy agree dh.
apply: hom_ext=> v.
have dc := @norm_differential_constant R (E n) (E n) (N n) (N n)
  (GN n) (GN n) setT y 0 (norm_full_domain_interior (N n) y).
have eqn := @aer_relative_derivatives_agree R n S (E n) (N n) (GN n)
  (aer_mean_field Xi) W0 setT h (fun _ => 0) y B 0 sy agree
  (fun z sz _ => zero z sz) dh dc _ (@aer_tangent_range R n m S high y v sy).
by rewrite hom_compE eqn !hom_zeroE.
Qed.
End FailureFormMinimal.
