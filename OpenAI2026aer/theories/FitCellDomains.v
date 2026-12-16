(** OpenAI (2026), Lemma 7.1. Restriction to the smaller fitting domains *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal ereal topology ring.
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
From Federer Require Import NormRegularityFiniteSum.
From Federer Require Import NormRegularityLocal.
From Federer Require Import ComplexScalarUP ComplexScalarSealed ComplexScalarLaws.
From Federer Require Import CoordinateProjection EuclideanCoordinateTopology.
From Federer Require Import MetricClosedBalls NormDifferentialLocal NormDifferentialDirectional.
From Federer Require Import CoveringFamilyUP NormRegularityOperations.
From OpenAI2026aer Require Import GluedOperator GluedProjection GluedMean GluedMinimal
  GluedJet.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitCellDomains.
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
Local Notation H := (Hom (E m) (E l)).
Local Notation ON d s := (@euclidean_operator_norm R d s).
Local Notation GO d s := (@euclidean_operator_norm_is_norm R d s).
Local Notation he d := (@coordinate_basisP R d).
Local Notation e d := (@coordinate_basis R d).
Local Notation GJ := (@aer_glued_operator_metric R (E m) H (N m) (ON m l)
  (GN m) (GO m l) m (e m) (he m)).
Local Notation minimal := (@aer_glued_minimal R m l T p q frame).


Local Notation ob := (@metric_open_ball R (X m)).
Local Notation jet := (@aer_glued_jet R (E m) (E l) (N m) (N l) (GN m) (GN l)).


(** Source for [aer_fit_cell_interior]: blueprint ce:fit.
    The metric and norm notions of an interior point
    agree for the base coordinates. *)
Lemma aer_fit_cell_interior (A : set (X m)) :
  open A -> forall x, A x -> norm_domain_interior (N m) A x.
Proof.
move=> oa x ax.
exact ((norm_domain_interior_neighbourhood (GN m) A x).2
  ((inner_norm_openP (IP m) A).1 oa x ax)).
Qed.

(** Source for [aer_fit_cell_region]: blueprint eq:ce:overlap.
    The comparison takes place on the intersection
    with the fixed domain of the limiting graph. *)
Lemma aer_fit_cell_region (A : set (X m)) y r :
  open A -> open (A `&` [set z | N m (z-y) < r]).
Proof.
move=> oa.
have same : [set z | N m (z-y) < r] = ob y r.
  apply/seteqP; split=> z.
  - by rewrite /metric_open_ball /mkset (metric_sym (y:X m)) inner_metric_distanceE.
  by rewrite /metric_open_ball /mkset (metric_sym (y:X m)) inner_metric_distanceE.
rewrite same.
exact (openI oa (@metric_open_ball_open R (X m) _ _)).
Qed.

(** Source for [aer_fit_cell_jet]: blueprint ce:fit.
    Reduce the order and enlarge the constant on an
    open part of the full domain. *)
Lemma aer_fit_cell_jet (A : set (X m)) f k h s B C :
  open A -> (h <= k)%N -> 0 < s -> B <= C ->
  jet setT f k s B -> jet A f h s C.
Proof.
move=> oa hk sp bc prior.
have [cf bd] := aer_glued_jet_restrict prior (fun x _ => I) (aer_fit_cell_interior oa).
split; first exact (norm_class_lower hk cf).
move=> i ih x ax z dz.
have pi : 0 <= (s^+i)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
exact (le_trans (bd i (leq_trans ih hk) x ax z dz) (ler_wpM2r pi bc)).
Qed.

(** Source for [aer_fit_flat_prior]: blueprint ce:fit.
    The initial graph has zero slope and zero second
    derivative on any ball. *)
Lemma aer_fit_flat_prior (A : set (X m)) :
  open A -> minimal A (fun _ => 0).
Proof.
move=> oa.
have inside := aer_fit_cell_interior oa.
exists (fun _ => 0), (fun _ => 0), (fun _ => 0); split.
- split.
  + exact (norm_class_constant (GN m) (GO m l) 0 2%N inside).
  + exact (norm_class_constant (GN m) GJ 0 1%N inside).
  + move=> x ax; exact (norm_differential_constant (GN m) (GN l) 0 (inside x ax)).
  + move=> x ax; exact (norm_differential_constant (GN m) (GO m l) 0 (inside x ax)).
  move=> x ax; exact (norm_differential_constant (GN m) GJ 0 (inside x ax)).
move=> x _; rewrite /aer_glued_mean.
apply: big1=> u _.
pose h0 := p (@aer_glued_projection R m l T p q frame (0,0) (e n u)).
have zero : @aer_glued_acceleration R m l T p q frame (0,0) (e n u) = 0.
  change (euclidean_rectangular_adjoint q ((0 : Hom (E m) H) h0 h0) = 0).
  by rewrite !hom_zeroE (lin0 (hom_linear _)).
by rewrite zero (lin0 (hom_linear _)) subrr.
Qed.
End FitCellDomains.
