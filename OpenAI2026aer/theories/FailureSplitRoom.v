(** OpenAI (2026), Lemma 7.2. The cells and their projections. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative NearestTube
  ProjectionMass ReferenceWeight TubeTilt SelectionChart BaseDistance InwardChartRadius
  ChartCoordinates InwardDistance InwardDistancePatch InwardDistanceBounds.
From Federer Require Import CoveringFamilyUP MeasureRestriction.
From Allard Require Import AllardLocalLimitStationary.
From Federer Require Import MetricDensities PositiveMetricDensityCarrier MeasureAlmostUP
  InnerNearestUP InnerConvex InnerNormTopologyAdapters NormRegularityLocal NormRegularityOperations.
From Federer1959 Require Import NearestPointDisplacements.
From Allard Require Import AllardLocalIntegralDensity.
From Federer Require Import InnerNormInequalities MeasureSupportLaws.
From OpenAI2026aer Require Import FailureTent InitialInfluence TentGeometry CurvaturePower.
From OpenAI2026aer Require Import OpenTube BorelJacobian ChartRestriction InwardOpenSurface LiftCurvature.
From Allard Require Import AllardLocalFirstVariation.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonOrthogonalChart.
From Federer Require Import CriticalManifoldClassLaws EuclideanSubmanifoldUP
  EuclideanRectangularAdjoint NormLinearDomainLaws InnerClosedBallConvex MetricClosedBalls.
From OpenAI2026aer Require Import GluedGraphCoordinates GluedJet GluedMinimal GluedProper
  InitialCylinder FailureBounds FitPatchData FailureWindow FailureGraphPatch FailureRestriction FailureChartData InwardAffine InwardSignedEstimate ChartVariation ContactInterior.
From OpenAI2026aer Require Import FailureChartFacts FailureWindowFit FailureGraphControl
  FailurePairs TiltBlock ShapeTrace.
From Federer Require Import TensorUP Bilinear LipschitzUP.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import ComparisonAdaptedProjections.
From OpenAI2026aer Require Import FailureChartCell FailureChartRoom.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitRoom.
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
Variables (f : E m -> E l) (y : X m) (ell : R).
Local Notation g := (@aer_glued_graph R m l p q 0 f).
Local Notation hor := (fun z : X n => (p (z-0) : X m)).
Local Notation vert := (fun z : X n => (q (z-0) : X l)).
Local Notation gap := (fun z : X n => N l (vert z-f (hor z))).
Local Notation disk t := (@metric_open_ball R (X m) y (t* ell)).
Local Notation S := (g @` disk 79 : set (X n)).
Local Notation S0 := (g @` disk 72 : set (X n)).
Local Notation pn := (@federer1959_nearest_point R n (closure S)).
Local Notation p0 := (@federer1959_nearest_point R n (closure S0)).
Local Notation W := (hor @^-1` disk 72).
Local Notation U1 := (@aer_failure_window R m l p q y (f y) (76* ell) (ell/2)).
Local Notation U0 := (U1 `&` (pn @^-1` W)).
Local Notation K := (@aer_failure_carrier R m l p q y (f y) (74* ell) (ell/4)).
Local Notation cyl r := (@aer_cylinder R m l 0 p q r).
Local Notation patch := (@aer_failure_graph_patch R m l p q f y ell).
Local Notation H := (Hom (E n) (E n)).
Local Notation J := (Hom (E n) H).

Variable U : set (X n).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pi := (@grassmann_bundle_point R n m).
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation V0 := (@allard_local_open_restrict R n m U U0 V).
Local Notation mu0 := (@local_varifold_weight R n m U0 V0).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).
Variables (P0 G0 : Hom (E m) (E m)) (k : R).
Local Notation A0 := (disk 72).
Local Notation T0 := (@aer_inward_affine R (E m) y P0).
Local Notation T1 := (@aer_inward_inverse R (E m) y G0).
Local Notation chi := (fun z : X n => T1 (hor z)).
Local Notation psi := (fun x : X m => g (T0 x)).
Local Notation dom := (T0 @^-1` A0 : set (X m)).
Local Notation cb d := (@metric_closed_ball R (X d)).
Local Notation K0 := (cb m 0 (70* ell)).
Local Notation data := (@aer_failure_chart_data R m l p q f y ell P0 G0 k).
Hypotheses (ep : 0 < ell) (ch : data)
  (ctrl : @aer_failure_graph_control R m l p q f y ell).
Local Notation ob d := (@metric_open_ball R (X d)).
Local Notation change := (aer_failure_chart_change ch).
Local Notation aft := (aer_inward_affineK y change).
Local Notation back := (aer_inward_inverseK y change).

(** Source for [aer_failure_split_affine]: blueprint ce:failed,
    eq:ce:physicalparameters. Parameter distances are
    compared with distances on the original plane. *)
Lemma aer_failure_split_affine (x z : X m) :
    N m (T0 x-T0 z) <= N m (x-z).
Proof.
rewrite /aer_inward_affine opprD addrACA subrr addr0 -(linB (hom_linear P0)).
exact (aer_failure_chart_lower ch _).
Qed.

(** Source for [aer_failure_split_inverse]: blueprint ce:failed. *)
Lemma aer_failure_split_inverse (x z : X m) :
    N m (T1 x-T1 z) <= (101/100)*N m (x-z).
Proof.
rewrite /aer_inward_inverse opprD addrACA subrr addr0 -(linB (hom_linear G0)).
exact (aer_failure_chart_upper ch _).
Qed.

(** Source for [aer_failure_split_horizontal]: blueprint ce:failed. *)
Lemma aer_failure_split_horizontal (x z : X n) :
    N m (hor x-hor z) <= N n (x-z).
Proof.
by rewrite /= !subr0 -(linB (hom_linear p)); exact
  (menne_projection_contract (mk2_8_2_projections_menne frame) (x-z)).1.
Qed.

(** Source for [aer_failure_split_extension]: blueprint ce:failed.
    Compare a ball in the ambient space with the ball
    in the parameter domain. *)
Lemma aer_failure_split_extension (x : X n) (w : X m) :
    cb n (g w) (ell/4096) x -> cb m (T1 w) (ell/512) (chi x).
Proof.
rewrite /metric_closed_ball /= !inner_metric_distanceE=> small.
have high := aer_failure_split_inverse w (hor x).
have low := aer_failure_split_horizontal (g w) x.
rewrite (aer_failure_graph_origin ctrl w).1 in low.
by have pos := ep; lra.
Qed.

(** Source for [aer_failure_split_image]: blueprint ce:failed.
    The footpoint of an entry can be recovered from
    its coordinates on the restricted graph. *)
Lemma aer_failure_split_image x :
    S0 x -> dom (chi x) /\ psi (chi x) = x.
Proof.
move=> [z dz <-].
by rewrite /preimage /= (aer_failure_graph_origin ctrl z).1 back.
Qed.

(** Source for [aer_failure_split_map]: blueprint ce:failed.
    This Lipschitz bound is also used to estimate the
    measure of a set of fibres by its horizontal image. *)
Lemma aer_failure_split_map :
    @is_metric_lipschitz_bound R (X m) (X n) K0 psi 2.
Proof.
split; first by rewrite ler0n.
have big x (ax : K0 x) : disk 80 (T0 x).
  have le : 72*ell < 80*ell by rewrite ltr_pM2r // ltr_nat.
  exact (lt_trans ((aer_failure_chart_compact ch).2 x ax) le).
move=> x z hx hz; rewrite !inner_metric_distanceE.
apply: (le_trans (andP (aer_failure_graph_distances ctrl (big _ hx) (big _ hz))).2).
exact (ler_wpM2l (ler0n R 2) (aer_failure_split_affine x z)).
Qed.

Variables (w a : X m) (r : R).
Hypotheses (near0 : N m (y-w) < 30*ell) (centre : cb m (T1 w) (ell/512) a)
  (rp : 0 < r) (room : ell/512+128*r <= ell/8) (short : 128*r*(1+1) <= ell/512).

(** Source for [aer_failure_split_domain]: blueprint ce:failed.
    There is room for the enlarged cell inside the compact
    set on which the variation is computed. *)
Lemma aer_failure_split_domain : cb m (T1 w) (ell/8) `<=` K0.
Proof.
have pos := ep.
have bound : N m (w-y) <= 66*ell.
  by rewrite -opprB inner_normN; move: near0; lra.
have small : ell/32 <= ell/2 by lra.
have eqn : 4*(ell/32) = ell/8 by field.
by rewrite -eqn; exact (@aer_failure_chart_cell R m l p q f y ell P0 G0 k
  ep ch w (ell/32) bound small).
Qed.

(** Source for [aer_failure_split_large]: blueprint ce:failed.
    The same centre is used for testing and for the
    configuration estimate on the smaller ball. *)
Lemma aer_failure_split_large :
    [ /\ cb m a (128*r) `<=` K0, K0 a & N m (T0 a-y) <= 32*ell ].
Proof.
have sub : cb m a (128*r) `<=` K0.
  move=> x hx; apply: aer_failure_split_domain.
  exact (le_trans (metric_triangle _ _ _) (le_trans (lerD centre hx) room)).
have at0 : cb m a (128*r) a by rewrite /metric_closed_ball /= mdistxx mulr_ge0 ?ler0n ?ltW.
split=> //; first exact (sub _ at0).
have close := aer_failure_split_affine a (T1 w).
rewrite back in close.
have tri := inner_norm_triangle (IP m) (T0 a-w) (w-y).
rewrite addrA subrK -[w-y]opprB inner_normN in tri.
move: centre near0 ep; rewrite /metric_closed_ball /= metric_sym inner_metric_distanceE.
by lra.
Qed.

(** Source for [aer_failure_split_inside]: blueprint ce:failed,
    eq:ce:charge. The horizontal positions of these
    footpoints satisfy the room required in the conclusion. *)
Lemma aer_failure_split_inside z :
    ob m a (4*r) z -> K0 z /\ N m (T0 z-w) <= 1*ell/16.
Proof.
move=> hz.
have small : 4*r <= 128*r by move: rp; lra.
have [sub _ _] := aer_failure_split_large.
split; first exact (sub _ (le_trans (ltW hz) small)).
have bound := aer_failure_split_affine z (T1 w).
rewrite back in bound.
apply: (le_trans bound); rewrite -inner_metric_distanceE metric_sym.
apply: le_trans (metric_triangle _ a _) _.
apply: (le_trans (lerD centre (ltW hz))).
by move: ep short; lra.
Qed.
End FailureSplitRoom.
