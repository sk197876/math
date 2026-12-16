(** Menne (2010), 3.1, p. 379.
    The density of the local product of a tangential
    Lebesgue measure and a transverse Radon measure
    is the transverse point mass. The calculation is
    local and includes transverse points of zero mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanBlockCoordinates EuclideanLebesgueDimensions EuclideanBallVolume ProductMeasure
  MeasureUP MeasureBasic RadonMeasureUP MetricClosedBalls ClosedBallMeasureContinuity
  ExtendedRealOrderTopology PositiveRadiusLimits PositiveRadiusLimitBounds PositiveRadiusLowerApproximation
  MetricDensities PartialFunctionUP.
From Allard Require Import AllardFirstVariationDerivative.
From Menne2010 Require Import LayerProductBallBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LayerProductDensity.
Variables (R : realType) (k l : nat).
Local Notation IP n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (IP k)).
Local Notation Y := (inner_metric_space (IP l)).
Local Notation Z := (inner_metric_space (IP (k+l))).
Local Notation join := (@euclidean_block_join R k l).
Local Notation volume r := (euclidean_unit_ball_volume R k*r^+k).
Variables (nu : set Y -> \bar R) (mu : set Z -> \bar R).
Hypotheses (measure_nu : is_measure nu) (radon_nu : is_radon_measure nu).
Local Notation product := (product_measure (@euclidean_lebesgue_is_measure R k) measure_nu).

Theorem menne_layer_density_from_ball_bounds (z : Z) (y : Y) (d : R) :
  0 < d ->
  (forall r : R, 0 < r -> r < d ->
    ((volume r)%:E * nu [set y] <= mu (@metric_closed_ball R Z z r) <=
      (volume r)%:E * nu (@metric_closed_ball R Y y r))%E) ->
  partial_function_graph (metric_density k mu) z (nu [set y]).
Proof.
move=> positive_d local_bounds.
pose f := metric_ball_density k mu z.
pose atom := nu [set y].
have quotient_bounds r : 0 < r -> r < d ->
    (atom <= f r <= nu (@metric_closed_ball R Y y r))%E.
  move=> positive_r r_d.
  have positive_v := @metric_ball_density_denominator_positive R k r positive_r.
  have /andP [lower upper] := local_bounds r positive_r r_d.
  rewrite /f /metric_ball_density inver (gt_eqF positive_v) /atom.
  apply/andP; split.
  - rewrite (lee_pdivlMr _ _ positive_v).
    by rewrite (muleC (nu [set y]) (volume r)%:E).
  - rewrite (lee_pdivrMr _ _ positive_v).
    by rewrite (muleC (nu (@metric_closed_ball R Y y r)) (volume r)%:E).
have lower_limit : (atom <= positive_radius_lower_limit f)%E.
  apply: (@positive_radius_lower_eventual_bound R f atom d positive_d)=> r /andP [hr hd].
  exact: (andP (quotient_bounds r hr hd)).1.
have zero_ball : @metric_closed_ball R Y y 0 = [set y].
  apply/seteqP; split=> u.
  - move=> hu; have dist_zero : mdist y u = 0 by apply/le_anti/andP; split; [exact: hu | exact: mdist_ge0].
    change (u = y); symmetry.
    apply/eqP; move: dist_zero=> /eqP.
    by rewrite inner_metric_distanceE inner_norm_eq0 subr_eq0.
  - by move=> ->; rewrite /metric_closed_ball /= mdistxx.
have derivation_nu := @radon_derivation_measure R l nu measure_nu radon_nu.
have upper_limit : (positive_radius_upper_limit f <= atom)%E.
  rewrite leNgt; apply/negP=> h.
  have [q [below_q above_q]] := @extended_rationals_order_dense R _ _ h.
  have atom_below : (nu (@metric_closed_ball R Y y 0) < (ratr q : R)%:E)%E.
    by rewrite zero_ball.
  have [e [positive_e small]] := @closed_ball_mass_right_neighbourhood R Y nu y 0 (ratr q : R)%:E
    derivation_nu (lexx 0) atom_below.
  have positive_min : 0 < Num.min d e by rewrite lt_min positive_d positive_e.
  have bound : (positive_radius_upper_limit f <= (ratr q : R)%:E)%E.
    apply: (@positive_radius_upper_eventual_bound R f _ _ positive_min)=> r /andP [hr hsmall].
    have /andP [hd he] : (r < d) && (r < e) by move: hsmall; rewrite lt_min.
    apply: le_trans (andP (quotient_bounds r hr hd)).2 _.
    apply: le_trans _ (ltW small).
    apply: (@measure_mono R Y nu measure_nu)=> u hu.
    by rewrite /metric_closed_ball /= add0r; exact: le_trans hu (ltW he).
  by move: (lt_le_trans above_q bound); rewrite ltxx.
have ordered := positive_radius_limits_ordered f.
apply/metric_density_graph; split; apply/le_anti/andP; split.
- exact: upper_limit.
- exact: le_trans lower_limit ordered.
- exact: le_trans ordered upper_limit.
- exact: lower_limit.
Qed.

Theorem menne_layer_product_density (x : X) (y : Y) (d : R) :
  0 < d ->
  (forall r : R, 0 < r -> r < d ->
    mu (@metric_closed_ball R Z (join (x,y)) r) =
    product (join @^-1` (@metric_closed_ball R Z (join (x,y)) r))) ->
  partial_function_graph (metric_density k mu) (join (x,y)) (nu [set y]).
Proof.
move=> positive_d local_product.
apply: (menne_layer_density_from_ball_bounds positive_d)=> r r0 r_d.
rewrite (local_product r r0 r_d).
exact: (@menne_layer_product_ball_bounds R k l nu measure_nu radon_nu x y r (ltW r0)).
Qed.

End LayerProductDensity.
