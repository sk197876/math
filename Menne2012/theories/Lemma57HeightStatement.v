(** Menne (2012), Lemma 5.7(8), p. 29. The comparison set
    transports a point to every nearby base fibre with
    transverse displacement at most the base displacement.
    The distance is the infimum in the fibre, and the base
    height is the supremum of that distance over the finite
    support of the multiple point. The coefficient is uniform
    in the exponent, including infinity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom CoveringFamilyUP MetricClosedBalls MetricSetDistanceUP ExtendedPositivePower
  EuclideanLebesgueDimensions EuclideanBallVolume RealMetricBackground LipschitzUP
  MeasureUP MeasureRestriction TotalScalarLpUP.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultiplePoints MatchingMetric ApproximationStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonHeightStatement.
Variables (R : realType) (m k Q : nat).
Local Notation IP k := (@euclidean_inner_productP R k).
Local Notation E := (R_n R (m+k)).
Local Notation X := (inner_metric_space (IP (m+k))).
Local Notation Y := (inner_metric_space (IP m)).
Local Notation Z := (inner_metric_space (IP k)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Variables (T : projection_grassmann R (m+k) m)
  (p : Hom E (R_n R m)) (q : Hom E (R_n R k)).
Variable j : Hom (R_n R m) E.
Variables (X1 : set Y) (f : Y -> menne_multiple_point_space Z Q).
Variables (mu : set X -> \bar R) (H : set X) (r L : R) (h : \bar R).

Definition menne2012_5_7_8_comparison_transport (base : set Y) (P : set X) : Prop :=
  forall z, P z -> forall x, base x ->
    exists w : X, P w /\ p w = x /\ mdist (q w : Z) (q z) <= mdist x (p z : Y).

Definition menne2012_5_7_8_fibre_distance (C P : set X) (d : X -> R) : Prop :=
  forall z, C z -> exists distance : Z -> R,
    is_metric_set_distance [set (q w : Z) | w in P `&` [set w | p w = p z]] distance /\
    d z = distance (q z).

Variable jperp : Hom (R_n R k) E.
Local Notation lift x y := ((j x+jperp y) : X).

Definition menne2012_5_7_8_relative_height (F : set Y) (d : X -> R) (g : Y -> R) : Prop :=
  forall x, F x ->
    (forall y, menne_qpoint_support (f x) y -> d (lift x y) <= g x) /\
    exists2 y, menne_qpoint_support (f x) y & d (lift x y) = g x.

Definition menne2012_5_7_8_height_conclusion (epsilon8 Gamma8 : R) : Prop :=
  forall (c : Y) (rho : R) (P : set X),
    let base := metric_closed_ball c rho in
    let F := base `&` X1 in
    let C := menne_cylinder T (j c) rho h in
    let E_psi := H `&` C in
    let defect := Leb (base `\` X1) in
    metric_open_ball (0:Y) r c -> 0 < rho -> rho <= r-inner_norm (IP m) c ->
    (defect <= (epsilon8*omega*rho^+m)%:E)%E ->
    (exists z, P z) -> P `<=` menne_cylinder T (j c) rho (+oo)%E ->
    menne2012_5_7_8_comparison_transport base P ->
    forall (d : X -> real_line_metric R) (g : Y -> real_line_metric R),
      menne2012_5_7_8_fibre_distance C P d -> menne2012_5_7_8_relative_height F d g ->
      [ /\ is_metric_lipschitz_bound C d (Num.sqrt 2),
        is_metric_lipschitz_bound F g (Num.sqrt 2*(1+L)) &
        forall exponent : \bar R, (1 <= exponent)%E ->
          let reciprocal := match exponent with EFin s => s^-1 | _ => 0 end in
          (total_scalar_lp_norm (measure_restrict mu E_psi) exponent d <=
            (Gamma8*Q%:R)%:E * (total_scalar_lp_norm (measure_restrict Leb F) exponent g +
              extended_positive_power defect (reciprocal+(m%:R)^-1)))%E ].

End ComparisonHeightStatement.
