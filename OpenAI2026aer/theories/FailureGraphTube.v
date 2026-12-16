(** OpenAI (2026), Lemma 7.2. The nearest point and the compact carrier *)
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
From MK2 Require Import ShapeOperatorContraction.
From Federer Require Import NormLinearDomainLaws.
From OpenAI2026aer Require Import NearestTube FailureWindowBounds FailureDiskProjection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [aer_failure_disk_room]: blueprint ce:failed.
    This is the margin in the nearest point criterion. *)
Lemma aer_failure_disk_room (R : realType) (e a c : R) :
    0 < e -> a < 76*e -> c < e -> a+2*c < 79*e.
Proof. by move=> ep h v; lra. Qed.

Section FailureGraphTube.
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
Local Notation S := (g @` disk : set (X n)).
Local Notation P0 := (@federer1959_nearest_point R n (closure S)).
Local Notation sf := (@mk2_second_fundamental_form_norm R n).

(** Source for [aer_failure_graph_tube]: blueprint ce:failed.
    Use the disk of radius 79 to obtain a projection on the
    open cylinder of radius 76. The support lying over the
    disk of radius 72 stays in a compact subset of this cylinder.
    All three radii are multiples of the fitting radius. *)
Theorem aer_failure_graph_tube b :
    0 <= b -> ell <= 1/16 -> 2* b* ell <= 1 ->
    @is_euclidean_submanifold R n m 2 S ->
    (forall z, S z -> forall B, @is_local_second_fundamental_form R n S z B ->
      (sf (norm_tangent_cone (N n) S z) B <= b%:E)%E) ->
    [ /\ @aer_nearest_tube R n m S U1 b,
      @is_metric_lipschitz_bound R (X n) (X n) U1 P0 64,
      (forall x, U1 x -> N n (x-P0 x) <= gap x),
      compact K /\ K `<=` U1 &
      forall x, U1 x -> W (P0 x) -> gap x <= ell/8 -> K x ].
Proof.
move=> bn tiny thin surf curv.
have e0 := ep.
have c1 : C <= 1 by have := small; lra.
have rp : 0 < 79* ell by lra.
have [unp rng lip] := @aer_failure_disk_projection R m l T p q frame
  A f k C L M D convex k3 cn jf fld y (79* ell) rp c1 sub.
have size := @aer_failure_window_size R m l p q A f k C L M D convex k3 cn
  jf fld y ell ep small sub.
pose psi := (fun t : X m => g (t+y)).
have enter x (ux : U1 x) : @aer_glued_projection_domain R m n psi (79* ell) 1 x.
  have [hx vx] := size _ ux.
  have le := @aer_failure_disk_room R ell.
  exact (@aer_failure_disk_entry R m l T p q frame f y (79*ell) x
    (le _ _ ep hx vx) (lt_le_trans vx tiny)).
have near x (ux : U1 x) : N n (x-P0 x) <= gap x.
  have np := (federer1959_nearest_point_specification (unp _ (enter x ux))).1.
  have hx := (size _ ux).1.
  have mem : S (g (hor x)).
    exists (hor x)=> //.
    rewrite /disk /metric_open_ball /= metric_sym inner_metric_distanceE.
    apply: lt_le_trans hx _; apply: (ler_wpM2r (ltW e0)); by rewrite ler_nat.
  have dist := inner_nearest_minimal_law np (subset_closure mem).
  by rewrite (@aer_glued_graph_vertical R m l T p q 0 frame f x) in dist.
split.
- constructor=> //.
  + exact (@aer_failure_window_open R m l p q y (f y) _ _).
  + by move=> x ux; exact (unp _ (enter x ux)).
  + by move=> x ux; exact (rng _ (enter x ux)).
  move=> x ux.
  have le := le_trans (near x ux) (ltW (size _ ux).2).
  exact (le_trans (ler_wpM2l (mulr_ge0 (ler0n R 2) bn) le) thin).
- split; first exact lip.1.
  by move=> x z ux uz; exact (lip.2 _ _ (enter x ux) (enter z uz)).
- exact near.
- split; first exact (@aer_failure_carrier_compact R m l T p q frame y (f y) _ _).
  exact (@aer_failure_window_inside R m l p q f y ell ep).
move=> x ux wx he.
exact (@aer_failure_window_support R m l T p q frame A f k C L M D convex k3 cn
  jf fld y ell ep small sub x _ ux wx (near x ux) he).
Qed.
End FailureGraphTube.
