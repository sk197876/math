(** OpenAI (2026), Lemma 7.2. Distances in the cylinder about a fitting graph *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureWindowBounds.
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
Variables (A : set (X m)) (f : E m -> E l) (k : nat) (C : R).
Variables (L : E m -> H) (M : E m -> J) (D : E m -> Hom (E m) J).
Hypotheses (convex : is_inner_convex A) (k3 : (3 <= k)%N)
  (cn : 0 <= C) (jf : jet A f k 1 C) (fld : fields A f L M D).
Local Notation g := (@aer_glued_graph R m l p q 0 f).
Local Notation Z x := (j + hom_comp i (L x)).
Variables (y : X m) (ell : R).
Local Notation big := (@metric_closed_ball R (X m) y (79* ell)).
Local Notation disk := (@metric_open_ball R (X m) y (79* ell)).
Local Notation hor := (fun x : X n => p (x-0)).
Local Notation vert := (fun x : X n => q (x-0)).
Local Notation gap := (fun x : X n => N l (vert x-f (hor x))).
Local Notation U1 := (@aer_failure_window R m l p q y (f y) (76* ell) (ell/2)).
Local Notation K := (@aer_failure_carrier R m l p q y (f y) (74* ell) (ell/4)).
Local Notation W := ((fun x : X n => (p x : X m)) @^-1`
  (@metric_open_ball R (X m) y (72* ell)) : set (X n)).
Hypotheses (ep : 0 < ell) (small : C <= 1/1024) (sub : big `<=` A).

(** Source for [aer_failure_window_change]: blueprint ce:failed.
    Compare the two vertical coordinates, one measured from
    the fixed centre and one from the point on the graph. *)
Lemma aer_failure_window_change u :
    N m (u-y) < 76* ell -> N l (f u-f y) <= ell/8.
Proof.
move=> h.
have e0 := ep.
have ay : big y by rewrite /big /metric_closed_ball /= mdistxx; lra.
have au : big u by rewrite /big /metric_closed_ball /= metric_sym inner_metric_distanceE; lra.
have lu := (@aer_failure_lipschitz R m l A f k C L M D convex k3 cn jf fld
  y u (@sub _ ay) (@sub _ au)).1.
have price := ler_wpM2r (inner_norm_nonnegative (IP m) (u-y)) small.
by lra.
Qed.

(** Source for [aer_failure_window_size]: blueprint ce:failed.
    The vertical discrepancy is less than the radius of
    the fitting ball. *)
Lemma aer_failure_window_size x : U1 x ->
    N m (hor x-y) < 76* ell /\ gap x < ell.
Proof.
move=> /aer_failure_windowE [px qx]; rewrite subr0; split=> //.
have le := aer_failure_window_change px.
have tri := inner_norm_triangle (IP l) (q x-f y) (-(f (p x)-f y)).
rewrite inner_normN opprB addrA subrK in tri.
by have e0 := ep; lra.
Qed.

(** Source for [aer_failure_window_inside]: blueprint ce:failed. *)
Lemma aer_failure_window_inside : K `<=` U1.
Proof.
move=> x /aer_failure_carrierE [h v]; apply/aer_failure_windowE.
by have e0 := ep; split; lra.
Qed.

(** Source for [aer_failure_window_support]: blueprint ce:failed.
    If the footpoint lies over the disk of radius 72, the
    horizontal coordinate of x lies in the disk of radius 74.
    Here distances are in units of the fitting radius. *)
Lemma aer_failure_window_support x z :
    U1 x -> W z -> N n (x-z) <= gap x -> gap x <= ell/8 -> K x.
Proof.
move=> ux wz d small0.
have [px _] := aer_failure_window_size ux.
rewrite subr0 in px small0 d.
have le := aer_failure_window_change px.
have proj := (menne_projection_contract (mk2_8_2_projections_menne frame) (x-z)).1.
rewrite (linB (hom_linear p)) in proj.
have zz : N m (p z-y) < 72* ell.
  by move: wz; rewrite /W /preimage /metric_open_ball /= metric_sym inner_metric_distanceE.
apply/aer_failure_carrierE; split.
- have tri := inner_norm_triangle (IP m) (p x-p z) (p z-y).
  have e0 := ep; rewrite addrA subrK in tri; lra.
have tri := inner_norm_triangle (IP l) (q x-f (p x)) (f (p x)-f y).
by rewrite addrA subrK in tri; lra.
Qed.
End FailureWindowBounds.
