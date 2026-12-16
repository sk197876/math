(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    Choice of the two domains of the coordinate system near a point. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness RealNormUP NormMetric TangentConeUP EuclideanSubmanifoldUP
  NormCoordinateSystemUP NormRegularity NormClassOneUP NormDifferentialUP FiniteCoordinates
  InnerNormTopologyAdapters EuclideanClosedSupportTubeNorm EuclideanDistributionMeasureContext
  EuclideanHomOperator EuclideanLinearJacobian HomInner NormRegularityOperations
  ContinuousOperatorUP EuclideanLebesgueDimensions HomInnerCoordinates
  HausdorffMeasure HausdorffClosedCoverAgreement BorelFamilyBasic
  PartialFunctionUP PartialFunctionBasic MetricSubsetBackground RealMetricBackground
  MeasureUP MeasureBasic MeasureRestriction MeasurePushforward MeasureScaleIntegral
  MeasureNullModification MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  BorelRegularMeasureUP TopologicalBorel MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalWeightRegularity
  AllardCompactnessStatement AllardLocalFirstVariation AllardBesicovitchMeasures
  AllardFiniteTangentProjector AllardFiniteMeanCurvature.
From OpenAI2026aer Require Import ChartCoordinates ChartIntegral CoordinateGradient
  ContainedWeight ChartConstancy ChartPatch.
From Federer Require Import NormOpenPreimage CompactLipschitzImageOrientation
  MeasureRectifiableSubset RectifiableSetUP EuclideanHausdorffLebesgue
  ClassOneDomainNullImage MetricDensities CurrentTangentDensityScale
  MeasureSupportLaws MeasureSupportUP.
From Allard Require Import AllardRectifiableVarifolds AllardRectifiableDensity AllardLocalIntegralDensity
  AllardLocalVarifoldRestriction AllardSetVarifold.
From OpenAI2026aer Require Import ContainedMinimality.
From Federer Require Import CriticalManifoldClassLaws SubmanifoldStraighteningLocalAgreement
  FiniteInnerSmoothSubmanifoldUP SubmanifoldStraighteningCoordinates NormBoundedLinearTopology
  NormOpenDomainLaws NormConvexConnected InnerConvex
  NormLinearDomainLaws NormClassZeroTopology SubmanifoldChartsUP MetricClosedBalls EuclideanClosedBallCompact CoveringFamilyUP.
From OpenAI2026aer Require Import RegularityStatement Minimality.
From OpenAI2026aer Require Import PatchMultiplicity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChartRestriction.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation E := (R_n R n).
Local Notation F := (R_n R m).
Local Notation X := (inner_metric_space hB).
Local Notation Y := (inner_metric_space hA).
Local Notation N := (inner_norm hB).
Local Notation G := (inner_norm_real_norm hB).
Local Notation M := (inner_norm hA).
Local Notation D := (inner_norm_real_norm hA).
Local Notation NX := (real_norm_metric_space G).
Local Notation NY := (real_norm_metric_space D).

(** Source for [aer_open_submanifold]: blueprint ce:constancy.
    Restrict the straightening of Federer (1969), 3.1.19(1),
    p. 231, to the given neighbourhood. *)
Lemma aer_open_submanifold (S W : set X) k :
  @is_euclidean_submanifold R n m k S -> open W ->
  @is_euclidean_submanifold R n m k (S `&` W).
Proof.
move=> surface ow x [sx wx].
have [T [C [f [g [Z chart]]]]] := surface x sx.
apply: (@submanifold_straightening_local_agreement R n m k (S `&` W) S W T C x f g Z
  chart ((inner_norm_openP hB W).1 ow) wx).
by move=> y wy; split; [move=> []|move=> sy].
Qed.

(** Source for [aer_chart_in_open]: blueprint ce:constancy,
    first sentence. Shrink the parameter domain and the ambient
    domain of a coordinate chart simultaneously. *)
Lemma aer_chart_in_open (S O : set X) (p : X) k :
  @is_euclidean_submanifold R n m k S -> S p -> open O -> O p ->
  exists (W : set X) (A : set Y) (phi : E -> F) (psi : F -> E),
    [ /\ open W, W p, W `<=` O & is_norm_coordinate_system G D S W A phi psi k ].
Proof.
move=> surface sp oo op.
have [T [V [phi [psi [tp [_ [cf [cg [maps [_ [image inv]]]]]]]]]]] :=
  submanifold_convex_coordinates surface sp.
have chart : is_norm_coordinate_system G D S T V phi psi k by constructor.
pose A := V `&` (psi @^-1` O).
pose W := T `&` (phi @^-1` A) `&` O.
have oO := (inner_norm_openP hB O).1 oo.
have oa := @norm_class_zero_open_preimage R F E M N D G V O psi (norm_class_continuous cg) oO.
have ow : @open [the topologicalType of NX] W.
  exact: (openI (@norm_class_zero_open_preimage R E F N M G D T A phi
    (norm_class_continuous cf) oa) oO).
have pt := norm_domain_interior_member G tp.
exists W,A,phi,psi; split.
- exact: (inner_norm_openP hB W).2 ow.
- split=> //; split=> //; split; first exact: maps.
  by rewrite /preimage /= (norm_coordinate_base_inverse chart sp pt).
- by move=> y [].
constructor.
- apply: (@norm_class_open_restriction R E F N M G D T W phi k _ _ cf).
  + by move=> y [[ty _] _].
  move=> y wy; exact: (norm_domain_interior_neighbourhood G W y).2 (ow y wy).
- apply: (@norm_class_open_restriction R F E M N D G V A psi k (@subIsetl _ _ _) _ cg).
  move=> y ay; exact: (norm_domain_interior_neighbourhood D A y).2 (oa y ay).
- by move=> y [[_ ay] _].
- apply/seteqP; split.
  + move=> _ [x [vx ox] <-].
    have [sy ty] := norm_coordinate_backward_membership chart vx.
    by split=> //; split=> //; split=> //; rewrite /preimage /= (inv x vx).
  move=> y [sy [[ty ay] _]]; exists (phi y)=> //.
  exact: (norm_coordinate_base_inverse chart sy ty).
by move=> x [vx _]; exact: inv.
Qed.

(** Source for [aer_chart_ball]: blueprint ce:constancy,
    first sentence. Take a ball with compact closure in the
    parameter domain. *)
Lemma aer_chart_ball (A : set Y) (x : F) :
  norm_domain_interior M A x ->
  exists (P : set Y) (B : set NY), compact P /\ P `<=` A /\
    [ /\ open B, connected B, B x & B `<=` P ].
Proof.
move=> ax.
have ay := (inner_norm_openP hA (interior (A : set NY))).2 (open_interior _).
have near := ay x ((norm_domain_interior_neighbourhood D A x).1 ax).
have [r r0 small] := (metricType_numDomainType.nbhs_mdistP (x : Y) _).1 near.
pose P := metric_closed_ball (x : Y) (r/2).
pose B := metric_open_ball (x : NY) (r/2).
have pos : 0 < r/2 by rewrite divr_gt0.
have half : r/2 < r by rewrite ltr_pdivrMr ?ltr0n // ltr_pMr ?ltr1n.
exists P,B; split; first exact: (@euclidean_closed_metric_ball_compact R m x (r/2)).
split.
- move=> y py; exact: nbhs_singleton (small y (le_lt_trans py half)).
split.
- exact: metric_open_ball_open.
- apply: (@norm_inner_convex_connected R F M D B).
  have same : B = [set y : F | M (y-x) < r/2].
    apply/seteqP; split=> y; rewrite /B /metric_open_ball /= metric_sym real_norm_metric_distanceE //.
  rewrite same; exact (@norm_open_ball_convex R F M D x (r/2)).
- by change (mdist (x : NY) x < r/2); rewrite mdistxx.
by move=> y; rewrite /B /P /metric_open_ball /metric_closed_ball /=
  real_norm_metric_distanceE inner_metric_distanceE; exact: ltW.
Qed.
End ChartRestriction.
