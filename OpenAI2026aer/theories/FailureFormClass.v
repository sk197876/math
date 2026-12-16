(** OpenAI (2026), Lemma 7.2. Dependence of curvature on the jet *)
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
From OpenAI2026aer Require Import GluedJet FailureAssembly.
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

Section FailureFormClass.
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

(** Source for [aer_failure_form_class]: blueprint ce:failed,
    eq:ce:physicalparameters. Both arguments of the second
    fundamental form are arbitrary ambient vectors. *)
Theorem aer_failure_form_class k : norm_class GP GY setT II k.
Proof.
have [r [b hb]] := @hom_space_finite_basis R (E n) (E n) n (e n) (he n) n (e n) (he n).
apply: (@aer_failure_assembly R (E n) V P NP (ON n n) OY GP (GO n n) GY
  n r (e n) b (he n) hb II k)=> v.
apply: (@aer_failure_assembly R (E n) (E n) P NP (N n) (ON n n) GP (GN n) (GO n n)
  n n (e n) (e n) (he n) (he n) (fun z => II z v) k)=> w.
have full z (_ : @setT P z) := norm_full_domain_interior NP z.
have proj := @aer_glued_projection_class R m l T p q frame k.
have comp := (@aer_glued_product_projections R H J (ON m l) OJ (GO m l) GJ k).2.
have ch u : norm_class GP (GN m) setT (fun z => p (Q z u)) k.
  have cv := @norm_class_constant R P (E n) NP (N n) GP (GN n) setT u k full.
  have cq := @aer_class_apply R (E n) (E n) (N n) (N n) (GN n) (GN n)
    (ON n n) (GO n n) (op n n) P NP GP setT Q _ k proj cv.
  have bp := @norm_finite_linear_bounded R (E n) (E m) (N n) (N m) (GN n) (GN m)
    n (e n) (he n) p.
  exact (@norm_class_postcompose_linear R P (E n) (E m) NP (N n) (N m)
    GP (GN n) (GN m) setT _ p k bp cq).
have c1 := @aer_class_apply R (E m) H (N m) (ON m l) (GN m) (GO m l)
  OJ GJ oj P NP GP setT (fun z : P => z.2) _ k comp (ch v).
have c2 := @aer_class_apply R (E m) (E l) (N m) (N l) (GN m) (GN l)
  (ON m l) (GO m l) (op m l) P NP GP setT _ _ k c1 (ch w).
have bi := @norm_finite_linear_bounded R (E l) (E n) (N l) (N n) (GN l) (GN n)
  l (e l) (he l) i.
have ci := @norm_class_postcompose_linear R P (E l) (E n) NP (N l) (N n)
  GP (GN l) (GN n) setT _ i k bi c2.
have eqn : (fun z => II z v w) = (fun z : P =>
    i (z.2 (p (Q z v)) (p (Q z w))) - Q z (i (z.2 (p (Q z v)) (p (Q z w))))).
  by apply: funext=> z; exact (@aer_failure_form_jetE R m l T p q frame z v w).
rewrite eqn.
exact (norm_class_subtract ci
  (@aer_class_apply R (E n) (E n) (N n) (N n) (GN n) (GN n)
    (ON n n) (GO n n) (op n n) P NP GP setT Q _ k proj ci)).
Qed.
End FailureFormClass.
