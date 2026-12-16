(** OpenAI (2026), Lemma 7.2. Identification on the graph *)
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
From OpenAI2026aer Require Import GluedSecondForm FailureFormJet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureFormValue.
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
Local Notation II := (@aer_failure_form_jet R m l T p q frame).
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

(** Source for [aer_failure_form_value]: blueprint ce:failed,
    eq:ce:physicalparameters. Differentiate the tangent
    projector on the graph. The identity for the mixed
    entries applies before taking the trace. *)
Theorem aer_failure_form_value x :
    A x -> Xi (g x) = II (pair x).
Proof.
move=> ax; apply: hom_ext=> v; apply: hom_ext=> w.
have sx := (norm_coordinate_backward_membership chart ax).1.
have [U [B [ux [cb equal]]]] := @aer_tangent_projector_class R n m 0 S high (g x) sx.
have [F0 smooth] := (norm_class_firstP (GN n) (GO n n) U B).1 cb.
have db := norm_class_one_differential smooth ux.
have same y (sy : S y) (uy : U y) := esym (equal _ sy uy).2.
have [b form] := @allard_2_5_1_local_second_fundamental_form R n m S (g x) high sx.
have val := @aer_tensor_extension_value R n m S high U B (g x) _ b sx same db form v w.
have proj := @aer_glued_tangent_projection R m l T p q frame 0 A f oa convex cf
  x (pair x) ax (@df _ ax).
rewrite (@tensor _ sx b form) -val aer_tensor_extensionE proj aer_failure_form_jetE.
have rule := @aer_glued_form_identity R m l T p q frame 0 A f oa convex cf
  F M df dm x U B _ ax same db (p (Q (pair x) v)) (p (Q (pair x) w)).
by rewrite !(@aer_glued_projection_range R m l T p q frame (pair x)) in rule.
Qed.
End FailureFormValue.
