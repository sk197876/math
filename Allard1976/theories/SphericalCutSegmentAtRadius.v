(** Allard and Almgren (1976), proof of 3(2)–(4), p. 90.
    The integral count and Radon slicing give a radius with two
    support points. Apply 3(1b) to that open-ball restriction. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology cardinality set_interval.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric Hom MetricClosedBalls
  SubmanifoldCompactChartExistence RealMetricBackground ExtendedRealOrderTopology CoveringFamilyUP MeasureUP MeasureBasic MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic MeasureSubsetIntegral MeasureDensity MeasureSupport
  RadonMeasureUP NonnegativeSum LebesgueScalarMeasure HausdorffMeasure PartialFunctionUP PartialFunctionBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional.
From Allard1976 Require Import SphericalCutSupport SphericalCutRegularRadii SphereCountTwoPointRadii.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphericalCutSegmentAtRadius.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Y := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation G := (projection_grassmann R n 1).
Local Notation pi := (@grassmann_bundle_point R n 1).
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation LM := (@lebesgue_scalar_is_measure R).
Local Notation H := (@hausdorff_measure R X 1).
Variables (V : set GB -> \bar R) (a : X) (s : R).
Local Notation B r := (@metric_open_ball R X a r).
Local Notation C r := (@metric_closed_ball R X a r).
Local Notation cut r := (measure_restrict V (pi @^-1` B r)).
Local Notation variation r := (total_first_variation (cut r)).
Local Notation S := (measure_support (varifold_weight V) `&` C s).
Local Notation sphere r := [set x : X | mdist a x=r].
Local Notation count r := (nonnegative_sum (S `&` sphere r) (fun _ => (1:R)%:E)).
Local Notation F := (partial_function_total (fun r : Y => (count r : extended_real_line R))).

Theorem allard_almgren_3_segment_at_small_count_radius_of_finite_variation (w delta : R) :
  0 < s -> 0 <= delta < 1 -> is_varifold V ->
  (total_first_variation V setT < +oo)%E -> total_first_variation V (B s)=0%E ->
  measure_support (varifold_weight V) a -> is_measure_subset_integral Leb (`]0,s[%classic) F w%:E ->
  w <= (2+delta)*s ->
  exists (r : Y) (x y : X) (d : R) (T : G),
    (0 < r < s)%R /\ x != y /\ S `&` sphere r = [set x; y] /\ 0 < d /\
    (set_val T : Hom E E) (y-x) = y-x /\
    forall A : set GB,
      cut r A = (d%:E * H ([set (x+t*:(y-x) : X)%R | t in [set t : R | (0 < t < 1)%R]] `&`
        (fun z : X => ((z,T) : GB)) @^-1` A))%E.
Proof.
move=> s0 /andP[delta0 delta1] is_V finite_V stationary centre integral bound.
pose I := (`]0,s[%classic : set Y).
pose P := [set r : Y | I r -> is_radon_measure (variation r)].
have regular := (@measure_almost_everywhere_on_implication R Y Leb I [set r | is_radon_measure (variation r)]).1
  (@allard_almgren_3_radon_spherical_cuts_of_finite_variation R n V a s s0 is_V finite_V stationary).
have still r : r < s -> total_first_variation V (B r)=0%E.
  move=> rs.
  apply: (@measure_null_subset R X (total_first_variation V) (total_first_variation_is_measure is_V) _ (B s) _ stationary).
  move=> x near; exact: lt_trans near rs.
have included r : r < s -> measure_support (varifold_weight V) `&` sphere r `<=` S.
  move=> rs z [supported equal]; split=> //.
  by change (is_true (mdist a z <= s)); rewrite equal ltW.
have lower : measure_almost_everywhere_on Leb I [set r : Y | (2 <= count r)%E].
  apply/(@measure_almost_everywhere_on_implication R Y Leb I _).
  apply: (@measure_almost_everywhere_mono R Y Leb LM P _ _ regular)=> r Pr rI.
  have /andP[r0 rs] : 0 < r < s by move: rI; rewrite /I set_itvoo.
  exact: (@allard_almgren_3_spherical_cut_count_lower R n V a r S r0 centre is_V (still r rs) (Pr rI) (included r rs)).
have compact_S : compact S.
  have closed_S : closed S := @closedI X _ _ (@measure_support_closed R X (varifold_weight V))
    (@metric_closed_ball_closed R X a s).
  exact: (@subclosed_compact X S (C s) closed_S (@euclidean_inner_closed_ball_compact R n a s)
    (fun z hz => hz.2)).
have [r [x [y [radial [rP [distinct pair]]]]]] := @allard_almgren_3_6_two_point_sphere_at_regular_radius_ae
  R X S a s w delta P compact_S s0 delta0 delta1 lower integral bound regular.
have [r0 rs] := andP radial.
have in_I : I r by rewrite /I set_itvoo; exact radial.
have only : measure_support (varifold_weight V) `&` sphere r `<=` [set x; y].
  rewrite -pair=> z hz; exact: (conj (included r rs z hz) hz.2).
have [d [T [d0 fixed identity]]] :=
  @allard_almgren_3_spherical_cut_segment R n V a r x y r0 centre is_V (still r rs) (rP in_I) distinct only.
by exists r,x,y,d,T; repeat first [assumption | split].
Qed.

Theorem allard_almgren_3_segment_at_small_count_radius (w delta : R) :
  0 < s -> 0 <= delta < 1 -> is_varifold V -> total_first_variation V setT=0%E ->
  measure_support (varifold_weight V) a -> is_measure_subset_integral Leb (`]0,s[%classic) F w%:E ->
  w <= (2+delta)*s ->
  exists (r : Y) (x y : X) (d : R) (T : G),
    (0 < r < s)%R /\ x != y /\ S `&` sphere r = [set x; y] /\ 0 < d /\
    (set_val T : Hom E E) (y-x) = y-x /\
    forall A : set GB,
      cut r A = (d%:E * H ([set (x+t*:(y-x) : X)%R | t in [set t : R | (0 < t < 1)%R]] `&`
        (fun z : X => ((z,T) : GB)) @^-1` A))%E.
Proof.
move=> s0 delta_range is_V stationary centre integral upper.
have finite_V : (total_first_variation V setT < +oo)%E by rewrite stationary ltey.
have still := @measure_null_subset R X (total_first_variation V)
  (total_first_variation_is_measure is_V) (B s) setT (subsetT _) stationary.
exact: (allard_almgren_3_segment_at_small_count_radius_of_finite_variation s0 delta_range
  is_V finite_V still centre integral upper).
Qed.

End SphericalCutSegmentAtRadius.
