(** OpenAI (2026), Lemma 7.2. A parametric disk in the graph *)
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
From OpenAI2026aer Require Import GluedJet FailureJetBounds FailureGraph.
From MK2 Require Import ComparisonAdaptedProjections.
From Menne2012 Require Import ProjectionPairGeometry.
From Federer Require Import LipschitzUP TangentConeUP InnerNormInequalities.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureDiskGraph.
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

(** Source for [aer_failure_disk_graph]: blueprint ce:failed.
    Translate only the parameters. The ambient frame is fixed. *)
Lemma aer_failure_disk_graph :
    S0 = S /\ forall t, cb t -> D0 (t+y).
Proof.
split; last first.
  by move=> t; rewrite /cb /D0 /metric_closed_ball /=
    (metric_sym (0:X m)) (metric_sym y) !inner_metric_distanceE addrK subr0.
apply/seteqP; split.
- move=> _ [t ot <-]; exists (t+y)=> //.
  by move: ot; rewrite /ob /B /metric_open_ball /=
    (metric_sym (0:X m)) (metric_sym y) !inner_metric_distanceE addrK subr0.
move=> _ [x bx <-]; exists (x-y); last by rewrite subrK.
by move: bx; rewrite /ob /B /metric_open_ball /=
  (metric_sym (0:X m)) (metric_sym y) !inner_metric_distanceE subr0.
Qed.

(** Source for [aer_failure_disk_tangent]: blueprint ce:failed.
    The original graph differential takes its values in
    the tangent space to the relatively open disk. *)
Lemma aer_failure_disk_tangent :
    D0 `<=` A -> forall t, ob t -> forall v,
    norm_tangent_cone (N n) S0 (psi t) (Z (t+y) v).
Proof.
move=> sub t ot v.
have [same change0] := aer_failure_disk_graph.
rewrite same.
have ba : B `<=` A by move=> z bz; exact (sub _ (ltW bz)).
have ob0 := @metric_open_ball_open R (X m) y r.
have inside z (bz : B z) := (norm_domain_interior_neighbourhood (GN m) B z).2
  ((inner_norm_openP (IP m) B).1 ob0 z bz).
have bty : B (t+y).
  by move: ot; rewrite /ob /B /metric_open_ball /=
    (metric_sym (0:X m)) (metric_sym y) !inner_metric_distanceE addrK subr0.
have cf := norm_class_open_restriction ba inside
  (norm_class_lower (leq_trans (leqnSn 2) k3) jf.1).
have chart := @aer_glued_graph_chart R m l T p q 0 frame f B 2 ob0 cf.
have [sx wx] := norm_coordinate_backward_membership chart bty.
have [C1 dc] := (@norm_class_firstP R (E n) (E m) (N n) (N m) (GN n) (GN m)
  _ _).1 (norm_class_lower (leqnSn 1) (norm_coordinate_class_forward chart)).
have [_ _ df _ _] := fld.
have dg : has_norm_differential (N m) (N n) B g (p (psi t-0)) (Z (t+y)).
  rewrite (norm_coordinate_cancel chart bty).
  exact (@aer_glued_graph_differential R m l p q 0 f B (t+y) (L (t+y))
    (norm_differential_restrict ba (inside _ bty) (df _ (ba _ bty)))).
have [_ [_ tangent]] := norm_coordinate_tangent_inverse chart sx wx
  (norm_class_one_differential dc wx) dg.
by rewrite tangent; exists v.
Qed.
End FailureDiskGraph.
