(** Kolasiński, Lemma 10.13(1), eq:comparison-smooth:polynomial.
    The distance to the polynomial graph has no greater square-height
    integral than the vertical error. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct EuclideanRectangularAdjoint
  InnerMetric InnerNorm OrthogonalMaps CoveringFamilyUP MetricClosedBalls MetricSetDistanceUP MetricSetDistanceBasic
  MetricSetDistanceConstruction MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralComparison MeasureIntegralUniqueness MeasureIntegralBounds MeasureSubsetIntegral
  PartialFunctionUP PartialFunctionBasic PartialZeroExtension ExtendedRealOrderTopology SummableRealFunctionUP
  TopologicalBorel PolynomialFunctions PositiveRadiusLimits PositiveRadiusLimitBounds.
From Allard Require Import AllardGrassmann.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame ComparisonSquaredHeightIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicDistance.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Variables (T : projection_grassmann R n m) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (P : PolynomialFunction (E m) (E l)) (A : set (X n)) (mu : set (X n) -> \bar R).
Variables (C d0 : R) (exponent : nat).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Local Notation graph := ((fun x : X m => (j x+i (P x) : X n)) @` setT).
Local Notation cut r := (A `&` @metric_closed_ball R (X n) (0:X n) r).
Local Notation height z := (N l (q z-P (p z))).
Local Notation square h := (real_total_integrand (fun z => (h z)^+2)).

Theorem mk2_10_13_comparison_graph_distance_limsup :
  mk2_8_2_projections T p q -> P 0 = 0 -> is_measure mu ->
  (forall B, borel_set B -> measure_measurable mu B) -> 0 < d0 ->
  (forall r, 0 < r < d0 -> measure_measurable mu (cut r) /\ (mu (cut r) < +oo)%E /\
    exists w : R, is_measure_subset_integral mu (cut r) (square (fun z => height z)) w%:E /\ w <= C*r^+exponent) ->
  exists d : X n -> R,
    is_metric_set_distance graph d /\
    (forall r, 0 < r < d0 -> exists w : R, is_measure_subset_integral mu (cut r) (square d) w%:E /\
      w <= C*r^+exponent) /\
    (positive_radius_upper_limit (fun r : R => (r^-exponent)%:E * measure_subset_upper_integral mu (cut r) (square d)) <= C%:E)%E.
Proof.
move=> frame P0 measure_mu borel_mu d0_pos height_bound.
have [orth_j [orth_i [_ [decomposition _]]]] := mk2_9_2_comparison_frame frame.
have graph0 : graph (0:X n).
  exists (0:X m)=> //; by rewrite P0 !(lin0 (hom_linear _)) addr0.
have [distance laws] := @metric_set_distance_exists R (X n) graph (ltac:(by exists 0)).
have nonnegative z := metric_set_distance_nonnegative laws z.
have dominated z : distance z <= height z.
  pose y := (j (p z)+i (P (p z)) : X n).
  have graph_y : graph y by exists (p z).
  apply: le_trans (@metric_set_distance_lower R (X n) graph distance laws z y graph_y) _.
  rewrite inner_metric_distanceE /y.
  have parts : z-(j (p z)+i (P (p z))) = i (q z-P (p z)).
    have same := congr1 (fun w : E n => w-(j (p z)+i (P (p z)))) (decomposition z).
    by rewrite same (linB (hom_linear i)) opprD addrACA subrr add0r.
  by rewrite parts (orthogonal_map_norm (IP l) (IP n) orth_i).
have integral r : 0 < r < d0 -> exists w : R, is_measure_subset_integral mu (cut r) (square distance) w%:E /\
    w <= C*r^+exponent.
  move=> /[dup] near /andP[r0 _].
  have [measured [finite [w [I_w w_le]]]] := height_bound r near.
  have distance_bound z : cut r z -> 0 <= distance z <= r.
    move=> [_ Bz]; rewrite nonnegative.
    apply: le_trans (@metric_set_distance_lower R (X n) graph distance laws z 0 graph0) _.
    by rewrite metric_sym; exact Bz.
  have lip z y (_ : cut r z) (_ : cut r y) : `|distance z-distance y| <= 1*mdist z y.
    by rewrite mul1r; exact: metric_set_distance_lipschitz_one laws z y.
  have [v I_v] := @mk2_comparison_squared_height_subset_integral R (X n) mu (cut r) distance 1 r
    measure_mu borel_mu measured finite ler01 (ltW r0) distance_bound lip.
  exists v; split; first exact I_v.
  apply: le_trans _ w_le; rewrite -lee_fin.
  apply: (@measure_integral_monotone R (X n) mu measure_mu _ _ _ _ I_v I_w).
  apply: (@measure_almost_everywhere_mono R (X n) mu measure_mu _ _ _ (measure_almost_everywhere_true measure_mu)).
  move=> z _; case: (pselect (cut r z))=> hz.
  - exists ((distance z)^+2)%:E, ((height z)^+2)%:E; split.
    + by apply/partial_function_zero_extension_graph; left; split; [|rewrite real_total_integrand_graph].
    split.
    + by apply/partial_function_zero_extension_graph; left; split; [|rewrite real_total_integrand_graph].
    by rewrite lee_fin; exact: (@lerXn2r R 2 _ _ (nonnegative z) (le_trans (nonnegative z) (dominated z)) (dominated z)).
  exists 0%E, 0%E; split.
  - by apply/partial_function_zero_extension_graph; right.
  split; last exact: lexx.
  by apply/partial_function_zero_extension_graph; right.
exists distance; split; first exact laws.
split; first exact integral.
apply: (@positive_radius_upper_eventual_bound R _ C%:E d0 d0_pos)=> r /[dup] near /andP[r0 _].
have [w [I_w w_le]] := integral r near.
have value : measure_subset_upper_integral mu (cut r) (square distance) = w%:E :=
  measure_upper_integral_unique (measure_upper_integral_specification _ _) I_w.2.1.
rewrite value -EFinM lee_fin.
have power_positive : 0 < r^+exponent := exprn_gt0 exponent r0.
have inverse0 : 0 <= r^-exponent by rewrite invr_ge0 ltW.
have upper := ler_wpM2l inverse0 w_le.
by rewrite [(_^-1)*(C*_)]mulrCA mulVf ?gt_eqF // mulr1 in upper.
Qed.

End ComparisonDyadicDistance.
