(** OpenAI (2026), Lemma 7.2. Normal component of a chord of the graph. *)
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
From OpenAI2026aer Require Import GluedJet FailureJetBounds FailureGraph FailureDiskGraph FailureRestriction GluedMinimal FailureChordNearest.
From MK2 Require Import ComparisonAdaptedProjections.
From Menne2012 Require Import ProjectionPairGeometry.
From Federer Require Import LipschitzUP TangentConeUP InnerNormInequalities.
From Federer Require Import WhitneyNearestCenters InnerNearestUP NormalConeUP
  MetricLipschitzCompactImage.
From Federer1959 Require Import NearestPointDisplacements NearestPointContinuity NearestPointNormal.
From OpenAI2026aer Require Import ContactNearest GluedNearestPoint.
From Allard Require Import AllardFiniteTangentProjector.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureChordGraph.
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

Variables (f : E m -> E l) (y : X m) (ell : R).
Local Notation disk t := (@metric_open_ball R (X m) y (t* ell)).
Local Notation core t := (@metric_closed_ball R (X m) y (t* ell)).
Local Notation g := (@aer_glued_graph R m l p q 0 f).
Local Notation S := (g @` disk 79 : set (X n)).
Local Notation S0 := (g @` disk 72 : set (X n)).
Local Notation tau := (@allard_finite_tangent_projector R n m S0).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Hypothesis ep : 0 < ell.

Variables (d : nat) (C : R).
Hypotheses (surface : @is_euclidean_submanifold R n m 2 S0)
  (d3 : (3 <= d)%N) (small : 0 <= C <= 1)
  (jf : jet (disk 80) f d 1 C) (mf : minimal (disk 80) f).

(** Source for [aer_failure_chord_graph]: blueprint ce:failed,
    eq:ce:limitidentities. The tangent approximation in
    horizontal coordinates has quadratic error. The length
    of the chord dominates the horizontal distance. *)
Theorem aer_failure_chord_graph z x :
    core 66 z -> S0 x ->
    N n (x-g z-tau x (x-g z)) <= (N n (x-g z))^+2.
Proof.
move=> zz [u du <-].
have [L [M [D [fld _]]]] := mf.
have cv := @aer_failure_ball_convex R m y (80* ell).
have near : core 72 `<=` disk 80.
  have hi : 72* ell < 80* ell by rewrite ltr_pM2r // ltr_nat.
  by move=> t ht; exact (le_lt_trans ht hi).
have az : disk 80 z.
  have hi : 66* ell < 80* ell by rewrite ltr_pM2r // ltr_nat.
  exact (le_lt_trans zz hi).
have au := near u (ltW du).
have ob : @metric_open_ball R (X m) 0 (72* ell) (u-y).
  by move: du; rewrite /metric_open_ball /=
    (metric_sym (0:X m)) (metric_sym y) !inner_metric_distanceE subr0.
have tg := @aer_failure_disk_tangent R m l T p q frame (disk 80) f d C L M D
  d3 jf fld y (72* ell) near (u-y) ob (u-z).
have [same _] := @aer_failure_disk_graph R m l p q f y (72* ell).
rewrite same subrK in tg.
have su : S0 (g u) by exists u.
have first := @aer_failure_chord_nearest R n m S0 (g u) (g u-g z) _
  surface su tg.
apply: le_trans first _.
have raw := @aer_failure_graph_remainder R m l T p q frame (disk 80) f d C L M D
  cv d3 (andP small).1 jf fld u z au az (andP small).2.
rewrite mul1r -[g z-g u]opprB -[z-u]opprB -[(u-z)]scale1r -scaleNr (linZ (hom_linear _)) !scaleN1r
  -opprD !inner_normN in raw.
apply: le_trans raw _.
exact (lerXn2r 2 (inner_norm_nonnegative _ _) (inner_norm_nonnegative _ _)
  (@aer_failure_graph_lower R m l T p q frame f u z)).
Qed.
End FailureChordGraph.
