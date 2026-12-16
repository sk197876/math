(** OpenAI (2026), Lemma 7.2. The domain of the nearest point map *)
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
From OpenAI2026aer Require Import GluedJet FailureJetBounds FailureGraph FailureDiskGraph.
From MK2 Require Import ComparisonAdaptedProjections.
From Menne2012 Require Import ProjectionPairGeometry.
From Federer Require Import LipschitzUP TangentConeUP InnerNormInequalities.
From Federer Require Import WhitneyNearestCenters InnerNearestUP NormalConeUP
  MetricLipschitzCompactImage.
From Federer1959 Require Import NearestPointDisplacements NearestPointContinuity NearestPointNormal.
From OpenAI2026aer Require Import ContactNearest GluedNearestPoint.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureDiskProjection.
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
Variables (y : X m) (r : R).
Local Notation ob := (@metric_open_ball R (X m) 0 r).
Local Notation cb := (@metric_closed_ball R (X m) 0 r).
Local Notation B := (@metric_open_ball R (X m) y r).
Local Notation D0 := (@metric_closed_ball R (X m) y r).
Local Notation psi := (fun t : X m => g (t+y)).
Local Notation S := (g @` B : set (X n)).
Local Notation S0 := (psi @` ob : set (X n)).
Local Notation P0 := (@federer1959_nearest_point R n (closure S)).
Local Notation U0 := (@aer_glued_projection_domain R m n psi r 1).

(** Source for [aer_failure_disk_projection]: blueprint ce:failed.
    We use the graph over the full disk here. This leaves room to
    restrict the projection at the edge of a smaller disk. *)
Theorem aer_failure_disk_projection :
    0 < r -> C <= 1 -> D0 `<=` A ->
    [ /\ U0 `<=` federer1959_unp (closure S),
      (forall x, U0 x -> S (P0 x)) &
      @is_metric_lipschitz_bound R (X n) (X n) U0 P0 64 ].
Proof.
move=> rp c1 sub.
have [same change0] := @aer_failure_disk_graph R m l p q f y r.
have incl x (cx : cb x) := sub _ (change0 _ cx).
have drop (a b : E m) : a+y-(b+y) = a-b by rewrite opprD addrA addrAC addrK.
rewrite -same.
apply: (@aer_glued_nearest R m n psi (fun t => Z (t+y)) r 1 rp ltr01).
- split; first by rewrite ler0n.
  move=> a b ca cb0; rewrite !inner_metric_distanceE.
  have le := @aer_failure_graph_upper R m l T p q frame A f k C L M D
    convex k3 cn jf fld _ _ (incl a ca) (incl b cb0) c1.
  by rewrite !drop in le.
- move=> a b ca cb0.
  have le := @aer_failure_graph_lower R m l T p q frame f (a+y) (b+y).
  by rewrite !drop in le.
- exact (@aer_failure_disk_tangent R m l T p q frame A f k C L M D
    k3 jf fld y r sub).
move=> a b ca cb0.
have le := @aer_failure_graph_remainder R m l T p q frame A f k C L M D
  convex k3 cn jf fld _ _ (incl a ca) (incl b cb0) c1.
by rewrite !drop in le.
Qed.

(** Source for [aer_failure_disk_entry]: blueprint ce:failed.
    It suffices to take the horizontal coordinate of x as
    comparison parameter in the projection domain. *)
Lemma aer_failure_disk_entry (x : X n) :
    N m (p (x-0)-y)+2* N l (q (x-0)-f (p (x-0))) < r ->
    N l (q (x-0)-f (p (x-0))) < 1/16 -> U0 x.
Proof.
move=> sm h.
have nn := inner_norm_nonnegative (IP l) (q (x-0)-f (p (x-0))).
exists (p (x-0)-y); split.
  by rewrite /ob /metric_open_ball /= metric_sym inner_metric_distanceE subr0; lra.
rewrite subrK (@aer_glued_graph_vertical R m l T p q 0 frame f x) mul1r.
by split.
Qed.
End FailureDiskProjection.
