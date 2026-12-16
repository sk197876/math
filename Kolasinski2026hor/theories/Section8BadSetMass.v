(** MK2, Lemma 8.2(r) for a varifold on the whole Euclidean
    space. The shortened witnessing balls lie in the centred
    closed ball of radius 3s, which lies in the cylinder used
    to define Xi(s). *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import EuclideanInnerProduct InnerMetric MetricClosedBalls
  CoveringFamilyUP EuclideanClosedBallCompact MeasureUP RadonMeasureUP RadonBorelRegularity RealPower.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariation
  AllardFirstVariationFunctional.
From Menne2012 Require Import ApproximationBadSet.
From MK2 Require Import BadSetGoodScales BadSetCoverMass HeightCylinderGeometry
  Section8TiltMeasures Section8TiltBallBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Section8BadSetMass.
Variables (R : realType) (n m : nat).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation GB := (grassmann_bundle R n m).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation o := (0%R : X).
Local Notation exponent := (1 - (m%:R : R)^-1).
Local Notation K := ((4 : R)^+m.+1).
Local Notation mass measure t := (fine (measure (Ball o t))).

Theorem mk2_8_2_r_euclidean :
  exists N : nat, (0 < N)%N /\
  forall (V : set GB -> \bar R) (T : projection_grassmann R n m)
      (cylinder : set X) (r s gamma normalization : R),
    (2 <= m)%N -> 0 < r -> 0 < s < 2*r -> 0 < gamma <= 1 ->
    0 < normalization -> is_varifold V ->
    is_radon_measure (total_first_variation V) ->
    let mu := varifold_weight V in
    let variation := total_first_variation V in
    let tilt := mk2_hilbert_tilt T V in
    let squared_tilt := mk2_squared_tilt T V in
    (forall t, 0 < t < 4*r ->
      (1-1/2) * (normalization * t^+m) <= mass mu t /\
      mass mu t <= (1+1/2) * (normalization * t^+m)) ->
    (forall t, 0 < t < 4*r ->
      mass variation t < (gamma / K) * real_power (mass mu t) exponent) ->
    (forall t, 0 < t < 4*r -> mass tilt t < (gamma / K) * mass mu t) ->
    let W := mk2_closed_cylinder T o (3*s) (3*s) in
    (mu (menne_approximation_bad_set mu variation tilt m cylinder r gamma `&` Ball o s) <=
      (4 * m%:R * N%:R / (gamma^+2) *
        (real_power (fine (variation W)) exponent^-1 + fine (squared_tilt W)))%:E)%E.
Proof.
have [N [positive_N cover]] := @mk2_8_2_r_shortened_bad_set R n.
exists N; split=> //.
move=> V T cylinder r s gamma normalization dimension positive_r scale gamma_range
  positive_normalization is_V radon_variation /= centered_mass centered_variation centered_tilt.
have [measure_mu radon_mu] := allard_3_1 is_V.
have measure_variation := total_first_variation_is_measure is_V.
have [[measure_tilt radon_tilt] [measure_squared radon_squared]] := mk2_section8_tilt_radon T is_V.
have finite_centered t : 0 < t < 4*r ->
    (varifold_weight V (Ball o t) < +oo /\
     total_first_variation V (Ball o t) < +oo /\
     mk2_hilbert_tilt T V (Ball o t) < +oo)%E.
  move=> _.
  have compact_ball := @euclidean_closed_metric_ball_compact R n o t.
  split; first exact (@radon_compact_finite R X _ radon_mu _ compact_ball).
  split.
  - exact (@radon_compact_finite R X _ radon_variation _ compact_ball).
  - exact (@radon_compact_finite R X _ radon_tilt _ compact_ball).
rewrite (@mk2_8_2_q_bad_radius R X o m r gamma _ _ _
  measure_mu measure_variation measure_tilt finite_centered dimension
  (andP gamma_range).1 normalization positive_normalization centered_mass
  centered_variation centered_tilt cylinder s scale).
pose W := mk2_closed_cylinder T o (3*s) (3*s).
have compact_W : compact W := @mk2_closed_cylinder_compact R n m T o (3*s) (3*s).
apply: (cover m (varifold_weight V) (total_first_variation V) (mk2_hilbert_tilt T V)
  (mk2_squared_tilt T V) o cylinder W s r gamma dimension (andP scale).1 positive_r gamma_range
  measure_mu measure_variation measure_squared (radon_borel_regular measure_variation radon_variation)
  (radon_borel_regular measure_squared radon_squared)).
- split; first exact (@radon_compact_finite R X _ radon_mu _ compact_W).
  split.
  + exact (@radon_compact_finite R X _ radon_variation _ compact_W).
  + exact (@radon_compact_finite R X _ radon_squared _ compact_W).
- move=> x rho x_small /andP [_ rho_upper] y hy.
  have x_bound : mdist (0 : X) x <= s := x_small.
  have y_bound : mdist x y <= rho := hy.
  have rho_bound : rho < 2*s.
    by move: rho_upper; rewrite minr_pMr ?ler0n // lt_min=> /andP [].
  have triangle := metric_triangle (0 : X) x y.
  have in_ball : metric_open_ball (0 : X) (3*s) y.
    change (mdist (0 : X) y < 3*s); lra.
  exact: (interior_subset (@mk2_open_ball_in_cylinder R n m T o (3*s) y in_ball)).
- move=> x rho _ _.
  exact: (mk2_section8_squared_tilt_bound T is_V
    (@euclidean_closed_metric_ball_compact R n x rho)).
Qed.

End Section8BadSetMass.
