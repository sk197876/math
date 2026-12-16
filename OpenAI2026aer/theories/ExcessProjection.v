(** OpenAI (2026), Lemma 5.1. The exceptional set in coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom NormRegularity NormDifferentialUP
  NormClassOneUP.
From Federer Require Import NormAffineDilationDifferentials NormRegularityOperations
  NormDifferentialChain NormDifferentialLocal NormDifferentialArithmetic
  NormClassOneLaws NormClassZeroComposition NormOpenDomainLaws.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLinearJacobian FiniteCoordinates
  HilbertFormCompactness EuclideanHomOperator InnerNormInequalities.
From Federer Require Import CoveringFamilyUP MetricClosedBalls EuclideanClosedBallCompact.
From OpenAI2026aer Require Import BaseDilation DilationBall DilationJacobian
  CoordinateTest ScalarMetric DilationMetric SelectionChart DilationChart
  HeightCoordinates SelectionInterior SelectionStep NearestTube.
From Federer Require Import MetricSubsetBackground MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement.
From Federer1959 Require Import NearestPointContinuity.
From Federer Require Import NormDifferentialDirectional NormCoordinateSystemUP
  InnerNormDifferential InnerNearestUP InnerConvex EuclideanRectangularAdjoint
  NormalConeUP.
From OpenAI2026aer Require Import ChartCoordinates DilationRoom InwardHigher
  ContactInterior ContactNearest ContactTaylor ContactDual.

From Federer Require Import HausdorffMeasure HausdorffRestrictedLipschitz
  LipschitzUP EuclideanHausdorffLebesgue EuclideanLebesgueDimensions
  TopologicalBorel BorelFamilyBasic BorelContinuousRegion BorelFunctionUP
  BorelFunctionBasic MeasureUP MeasureBasic MeasureRestriction MeasurePushforward.
From OpenAI2026aer Require Import ContactBaseRoom CoordinateGradient CompactCoordinates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ExcessProjection.
Variables (R : realType) (m n : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation T := (R_n R m).
Local Notation E := (R_n R n).
Local Notation H := (Hom T E).
Local Notation Y := (inner_metric_space hA).
Local Notation X := (inner_metric_space hB).
Local Notation NT := (inner_norm hA).
Local Notation N := (inner_norm hB).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Local Notation e := (@coordinate_basis R m).
Variables (S U W : set X) (A : set Y) (phi : E -> T) (psi : T -> E).
Local Notation B := (@metric_open_ball R Y).
Local Notation C := (@metric_closed_ball R Y).

Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation bundle := (@metric_subset R GB (pt @^-1` U)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Variables (V : set bundle -> \bar R) (j : nat) (Z0 : E -> Hom E (R_n R j)).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation supp := (U `&` measure_support weight).
Local Notation g := (aer_height_coordinates S Z0).
Local Notation NJ := (inner_norm (@euclidean_inner_productP R j)).
Variables (k : R) (tube : @aer_nearest_tube R n m S U k)
  (M : T -> H) (C0 : E -> Hom E T) (b : nat).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).
Hypotheses (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M z))
  (bp : (2 <= b)%N) (image : psi @` A = S) (convex : is_inner_convex A)
  (reg : norm_class GT GN A psi b) (high : cls A psi b k)
  (metric : aer_contact_interior_metric A psi k)
  (narrow : forall z, A z -> k*NT z <= 1/6).

Variables (Q : set Y).
Hypotheses (cq : compact Q) (qa : Q `<=` A).
Local Notation patch := (psi @` Q).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation area :=
  (measure_pushforward (phi : X -> Y) (measure_restrict Ha patch)).

(** Source for [aer_excess_image]: blueprint ex:bottom.
    Use a continuous extension of the forward coordinate
    map to recognise a Borel image on the compact patch. *)
Lemma aer_excess_image (B0 : set Y) :
    borel_set B0 -> @borel_set X (psi @` (Q `&` B0)).
Proof.
move=> bb.
have [r [cr eqn]] := aer_compact_coordinates chart cq qa.
have eq : psi @` (Q `&` B0) = patch `&` (r @^-1` B0).
  apply/seteqP; split.
  - move=> _ [x [qx bx] <-].
    have py : patch (psi x) by exists x.
    by split=> //; rewrite /preimage /= (eqn _ py) (norm_coordinate_cancel chart (@qa _ qx)).
  move=> y [py by0]; rewrite /preimage /= (eqn _ py) in by0.
  move: py by0=> [x qx <-]; rewrite (norm_coordinate_cancel chart (@qa _ qx)).
  by move=> bx; exists x.
rewrite eq.
have cp := aer_chart_compact_image chart cq qa.
exact (borel_family_binary_intersection (borel_sets_family X)
  (closed_borel_set (compact_closed (@metric_hausdorff R X) cp))
  (borel_function_preimage (continuous_borel_function cr) bb)).
Qed.

(** Source for [aer_excess_preimage_borel]: blueprint ex:bottom.
    The backward chart only needs to be continuous on Q. *)
Lemma aer_excess_preimage_borel (B0 : set X) :
    borel_set B0 -> @borel_set Y (Q `&` (psi @^-1` B0)).
Proof.
move=> bb.
have bq := closed_borel_set (compact_closed (@metric_hausdorff R Y) cq).
pose f x := if pselect (Q x) then psi x else 0.
have bf : is_borel_function (f : Y -> X).
  apply: (@borel_continuous_region_extension Y X Q psi 0 bq)=> x qx.
  exact: (aer_euclidean_class_continuous
    (norm_class_continuous (norm_coordinate_class_backward chart)) (@qa _ qx)).
have eq : Q `&` (psi @^-1` B0) = Q `&` (f @^-1` B0).
  by apply/seteqP; split=> x [qx bx]; split=> //;
    rewrite /preimage /f /= in bx *; case: pselect bx.
by rewrite eq; exact (borel_family_binary_intersection (borel_sets_family Y)
  bq (borel_function_preimage bf bb)).
Qed.

(** Source for [aer_excess_volume]: blueprint ex:bottom.
    Apply the Lipschitz estimate to the chart inverse
    on the actual set of projected points. *)
Theorem aer_excess_volume (Z : set Y) : Z `<=` Q ->
    (vol Z <= ((2:R)^+m)%:E * area Z)%E.
Proof.
move=> zq.
have lip : @is_metric_lipschitz_bound R X Y patch phi 2.
  split; first exact (ler0n R 2).
  move=> _ _ [v qv <-] [u qu <-].
  rewrite !inner_metric_distanceE (norm_coordinate_cancel chart (@qa _ qv))
    (norm_coordinate_cancel chart (@qa _ qu)).
  have [lo _] := @aer_contact_chart_distance R m n A psi M b k bp
    (aer_tube_curvature tube) convex reg high dm metric narrow u v (@qa _ qu) (@qa _ qv).
  by lra.
have ze : psi @` Z `<=` patch by move=> _ [v zv <-]; exists v=> //; exact (zq _ zv).
have im : Z `<=` (phi @` (psi @` Z)).
  move=> x zx; exists (psi x); first by exists x.
  exact (norm_coordinate_cancel chart (@qa _ (zq _ zx))).
rewrite -(@euclidean_hausdorff_spherical_lebesgue R m Z).1
  (aer_compact_coordinate_mass chart qa) (setIidr zq).
exact (le_trans (measure_mono (@hausdorff_measure_is_measure R Y m) im)
  (@hausdorff_lipschitz_on_bound R X Y patch phi 2 m (psi @` Z) lip ze)).
Qed.

(** Source for [aer_excess_projection]: blueprint ex:bottom.
    A Lipschitz bound between support points suffices
    to estimate the measure of the projected high-tilt set. *)
Theorem aer_excess_projection :
    (forall x, supp x -> k*N (x-p x) <= 1/16) ->
    @is_metric_lipschitz_bound R X X (supp `&` (p @^-1` patch)) p 64.
Proof.
move=> small; split; first exact (ler0n R 64).
move=> x z [sx [u qu eu]] [sz [v qv ev]].
have [lo hi] := @aer_contact_base_projection R m n S U W A phi psi k tube M C0 b
  chart dc dm bp convex reg high metric narrow x z u v sx.1 sz.1
  (@qa _ qu) (@qa _ qv) eu ev (small _ sx).
by rewrite metric_sym !inner_metric_distanceE; lra.
Qed.
End ExcessProjection.
