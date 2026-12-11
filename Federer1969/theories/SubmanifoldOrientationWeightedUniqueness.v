(** Federer (1969), 4.1.31(2), p. 390:
    local nonnegative coefficients and their
    orienting fields agree on overlaps.
    The original bounded-density uniqueness
    gives almost equality. Continuity and
    positive Hausdorff mass on every open
    manifold patch give pointwise equality. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ModuleQuotient RealNormUP NormMetric
  NormMetricScaleContinuity NormDifferentialUP InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading ExteriorNorm
  CurrentCoefficientNorms CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationCurrentRepresentation BoundedCurrentDensityWeightedUniqueness
  ContinuousFullSupportAlmostEquality SubmanifoldHausdorffFullSupport
  HausdorffMeasure OpenSubspaceMeasure SubspaceBorelRegularMeasure
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section WeightedOrientationUniqueness.
Variable R : realType.
Hypothesis h2 : (1+1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation V := (exterior_power X m).
Local Notation VN := (@current_vector_mass R h2 n m).
Local Notation hVN := (@current_vector_mass_real_norm R h2 n m).
Local Notation VT := (real_norm_metric_space hVN).
Local Notation EN := (@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation H := (@hausdorff_measure R XT m).
Local Notation tau := (@open_subspace_measure R XT U (measure_restrict H B)).
Local Notation source := (@open_subspace_measure R XT B H).
Variables zeta eta : BT -> VT.
Hypothesis hBU : B `<=` U.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Hypothesis hFinite : forall K : set XT,
  compact K -> K `<=` U -> (H (B `&` K)< +oo)%E.
Hypothesis hZeta : @is_submanifold_orienting_field R h2 n m B zeta.
Hypothesis hEta : @is_submanifold_orienting_field R h2 n m B eta.
Variables S T : C.
Hypothesis hS : @is_submanifold_orientation_current R h2 n m U hU B zeta S.
Hypothesis hT : @is_submanifold_orientation_current R h2 n m U hU B eta T.

(** Source for [submanifold_orientation_weighted_pointwise_unique]:
    the overlap equation p1 eta1(b)
    equals p2 eta2(b) at every
    point in the proof of
    4.1.31(2), p. 390. This
    supporting comparison retains the actual
    Hausdorff integral on the original open
    domain, including zero coefficients. *)
Theorem submanifold_orientation_weighted_pointwise_unique (p q : R) :
  0<=p -> 0<=q -> p*:S=q*:T ->
  forall b : BT, p*:zeta b=q*:eta b.
Proof.
move=> hP hQ hEqual.
have [g [hOnG [_ [hBoundG [_ hRepG]]]]] :=
  @submanifold_orientation_current_representation R h2 n m U hU B
    zeta hBU hB hFinite hZeta S hS.
have [h [hOnH [_ [hBoundH [_ hRepH]]]]] :=
  @submanifold_orientation_current_representation R h2 n m U hU B
    eta hBU hB hFinite hEta T hT.
have hAlmost := @bounded_current_density_weighted_almost_unique R h2 n m U hU
  tau (fun x : UT=>g (set_val x)) (fun x : UT=>h (set_val x))
  S T p q hRepG hRepH (fun x=>hBoundG (set_val x))
  (fun x=>hBoundH (set_val x)) hP hQ hEqual.
have hTraceAlmost : measure_almost_everywhere source
    [set b : BT | p*:zeta b=q*:eta b].
  change (H (set_val @` (~` [set b : BT | p*:zeta b=q*:eta b]))=0%E).
  change (H (B `&` (set_val @`
    (~` [set x : UT | p*:g (set_val x)=q*:h (set_val x)])))=0%E)
    in hAlmost.
  apply: (measure_null_subset (@hausdorff_measure_is_measure R XT m) _ hAlmost).
  move=> x [b hb hX]; rewrite -hX; split; first exact: set_valP b.
  pose u : UT := exist _ (set_val b) (mem_set (@hBU (set_val b) (set_valP b))).
  exists u; last reflexivity.
  change (~(p*:g (set_val b)=q*:h (set_val b))).
  by rewrite (hOnG b) (hOnH b).
have hLeft : continuous (fun b : BT=>(p*:zeta b : VT)).
  have hScale := @real_norm_metric_scale_continuous R V VN hVN p.
  move=> b; exact (@continuous_comp BT VT VT zeta (fun v:VT=>p*:v) b
    (@submanifold_orienting_continuous R h2 n m B zeta hZeta b) (hScale (zeta b))).
have hRight : continuous (fun b : BT=>(q*:eta b : VT)).
  have hScale := @real_norm_metric_scale_continuous R V VN hVN q.
  move=> b; exact (@continuous_comp BT VT VT eta (fun v:VT=>q*:v) b
    (@submanifold_orienting_continuous R h2 n m B eta hEta b) (hScale (eta b))).
have hMeasure := @subspace_image_measure_laws R XT B H
  (@hausdorff_measure_is_measure R XT m).
exact: (@continuous_full_support_almost_equal R BT VT source
  (fun b=>(p*:zeta b : VT)) (fun b=>(q*:eta b : VT))
  hMeasure (@metric_hausdorff R VT)
  (@submanifold_hausdorff_trace_open_positive R n m B hB)
  hLeft hRight hTraceAlmost).
Qed.

(** Source for [submanifold_orientation_nonnegative_coefficient_unique]:
    a nonempty overlap has one
    nonnegative multiplicity in 4.1.31(2),
    p. 390. The original Euclidean
    unit-length convention identifies the
    coefficients, including their zero endpoint. *)
Theorem submanifold_orientation_nonnegative_coefficient_unique (p q : R) :
  0<=p -> 0<=q -> p*:S=q*:T -> B !=set0 -> p=q.
Proof.
move=> hP hQ hEqual [x hx].
pose b : BT := exist _ x (mem_set hx).
have hPoint := submanifold_orientation_weighted_pointwise_unique hP hQ hEqual b.
have hNorm := congr1 EN hPoint.
by rewrite !exterior_norm_scale (ger0_norm hP) (ger0_norm hQ)
  (submanifold_orienting_unit hZeta b) (submanifold_orienting_unit hEta b)
  !mulr1 in hNorm.
Qed.
End WeightedOrientationUniqueness.
