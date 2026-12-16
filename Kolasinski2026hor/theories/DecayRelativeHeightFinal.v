(** Kolasiński, Lemma 9.21, eq:hs-fst. Multiply the estimate
    at exponent two by the scale in the definition of phi. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanRectangularAdjoint CoveringFamilyUP MetricClosedBalls LipschitzUP EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureUP MeasureRestriction MeasureSubsetIntegral BorelRegularMeasureUP MeasurableFunctionUP SummableRealFunctionUP
  RealNormUP NormMetric TotalScalarLpUP RealPower ExtendedPositivePower.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import ApproximationStatement MultiplePoints MatchingMetric.
From Menne2012 Require Import Lemma57HeightStatement.
From MK2 Require Import Section8LemmaSetting DecayExcess DecayRelativeHeightEstimate DecayRelativeHeightScale.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayRelativeHeightFinal.
Variables (R : realType) (k l Q : nat).
Local Notation n := (k+l)%N.
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation M := (menne_multiple_point_space (X l) Q).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation omega := (@euclidean_unit_ball_volume R k).
Local Notation L2 mu a := (total_scalar_lp_norm mu (2:R)%:E a).
Variables (T : projection_grassmann R n k) (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (mu : set (X n) -> \bar R) (H S : set (X n)) (r s L eta Gamma : R) (h : \bar R).
Variables (A : set (X k)) (f : X k -> M) (v : X k -> X l).
Local Notation D := (@metric_closed_ball R (X k) (0:X k) s).
Local Notation C := (menne_cylinder T (j (0:X k)) s h).
Local Notation base := (measure_restrict Leb (D `&` A)).
Local Notation small := (measure_restrict mu S).
Local Notation vert := (fun z : X n => N l (q z-v (p z))).
Local Notation distance := (fun x : X k => menne_matching_distance (f x) (menne_repeated_point Q (v x))).
Local Notation deficit := (Leb (D `\` A)).
Local Notation power := (real_power s (- (k.+2%:R/2))).
Local Notation d2 := (real_total_integrand (fun z => (vert z)^+2)).

Theorem mk2_9_21_normalised_height_bound (w : R) :
  (0 < Q)%N -> 0 < s -> s <= r -> 0 <= Gamma -> mk2_8_2_projections T p q ->
  is_measure mu -> is_borel_regular_measure mu -> (mu setT < +oo)%E ->
  S `<=` C -> mu (S `\` H) = 0%E ->
  is_metric_lipschitz_bound A f L ->
  (forall x y, D x -> D y -> mdist (v x) (v y) <= mdist x y) ->
  (deficit <= (eta*omega*s^+k)%:E)%E ->
  @menne2012_5_7_8_height_conclusion R k l Q T p q j A f mu H r L h i eta Gamma ->
  measure_measurable mu S -> 0 <= w ->
  @is_measure_measurable_function R (X n)
    [the topologicalType of real_norm_metric_space (scalar_absolute_value_norm R)] small (total_scalar_function vert) ->
  is_measure_subset_integral mu S d2 w%:E ->
  (mk2_9_8_normalised_excess s k.+2 (measure_subset_upper_integral mu S d2) <=
    (Gamma*Q%:R*power)%:E * (L2 base distance+extended_positive_power deficit (1/2+(k%:R)^-1)))%E.
Proof.
move=> Q0 s0 sr Gamma0 frame measure_mu regular_mu finite_mu inside carried lip_f lip_v holes menne
  measured w0 measured_vert vertical.
have height := @mk2_9_21_vertical_height_norm_bound R k l Q T p q mu H S r s L eta Gamma h A f v
  Q0 s0 sr Gamma0 frame measure_mu regular_mu finite_mu inside carried lip_f lip_v holes menne.
have d0 x : 0 <= vert x := inner_norm_nonnegative _ _.
rewrite (@mk2_9_21_normalised_vertical_ltwo R (X n) mu S vert s w k.+2 measure_mu measured s0 w0 d0 measured_vert vertical).
have power0 : (0 <= power%:E)%E by rewrite lee_fin; exact: real_power_nonnegative.
have scaled := lee_wpmul2l power0 height.
by rewrite muleA (muleC power%:E (Gamma*Q%:R)%:E) -EFinM in scaled.
Qed.

End DecayRelativeHeightFinal.
