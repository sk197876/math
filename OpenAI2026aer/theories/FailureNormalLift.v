(** OpenAI (2026), Lemma 7.2. A spanning family of normal vectors *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureNormalLift.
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

(** Source for [aer_failure_normal_lift]: blueprint ce:failed
    and eq:st:centre. Lift the vertical coordinate and subtract
    the horizontal lift of the adjoint. *)
Definition aer_failure_normal_lift (L : H) : Z := i - hom_comp j (ad L).

(** Source for [aer_failure_normal_coordinates]: blueprint ce:failed.
    The vertical component has a fixed left inverse. *)
Lemma aer_failure_normal_coordinates L v :
    p (aer_failure_normal_lift L v) = -ad L v /\
    q (aer_failure_normal_lift L v) = v.
Proof.
have [_ [_ [_ [_ [pj [qi [pi [qj _]]]]]]]] := mk2_9_2_comparison_frame frame.
by rewrite /aer_failure_normal_lift (linB (hom_eval_linear _)) hom_compE
  !(linB (hom_linear _)) pi pj qi qj sub0r subr0.
Qed.

(** Source for [aer_failure_normal_pairing]: blueprint ce:failed.
    The adjoint gives the horizontal component which cancels
    the pairing of the two vertical components. *)
Lemma aer_failure_normal_pairing (L : H) u v :
    B n u (push L v) = B m (p u+ad L (q u)) v.
Proof.
rewrite (linD (hom_eval_linear _)) hom_compE
  (bilDr (inner_bilinear (IP n))) (bilDl (inner_bilinear (IP m)))
  !euclidean_rectangular_adjoint_pairing (inner_symmetric (IP l) (q u))
  (inner_symmetric (IP m) (ad L (q u))) euclidean_rectangular_adjoint_pairing.
by [].
Qed.

(** Source for [aer_failure_normal_range]: blueprint ce:failed.
    A nonpositive pairing with the lift of the horizontal
    component forces that component to vanish. *)
Theorem aer_failure_normal_range (L : H) (S : set (X n)) x :
    norm_tangent_cone (N n) S x = range (push L) ->
    range (aer_failure_normal_lift L) = inner_normal_cone (N n) (B n) S x.
Proof.
move=> tan.
apply/seteqP; split.
- move=> _ [w _ <-] v; rewrite tan=> [[t _ <-]].
  have [left right] := aer_failure_normal_coordinates L w.
  by rewrite aer_failure_normal_pairing left right addNr (bil0l (inner_bilinear (IP m))).
move=> u normal.
pose v := p u+ad L (q u).
have tv : norm_tangent_cone (N n) S x (push L v) by rewrite tan; exists v.
have le := normal _ tv.
rewrite aer_failure_normal_pairing  -(inner_norm_sqr (IP m)) in le.
have nil : v = 0.
  have nz : (N m v)^+2 = 0 by apply/eqP; rewrite eq_le le sqr_ge0.
  have nul : N m v = 0 by apply: inner_norm_value; [exact (lexx _)|rewrite expr0n -(inner_norm_sqr (IP m)) nz].
  by apply/eqP; rewrite -(inner_norm_eq0 (IP m)) nul.
have eqn : p u = -ad L (q u) by rewrite -[p u](addrK (ad L (q u))) -/v nil sub0r.
have [_ [_ [_ [dec _]]]] := mk2_9_2_comparison_frame frame.
exists (q u)=> //.
rewrite /aer_failure_normal_lift (linB (hom_eval_linear _)) hom_compE.
by rewrite [RHS](dec u) eqn -[ - ad L (q u)]sub0r (linB (hom_linear j)) (lin0 (hom_linear j)) sub0r addrC.
Qed.
End FailureNormalLift.
