(** Kolasiński, Lemma 9.7(g). The squared tilt is carried by the
    support of the weight. Apply the cone height bound of (1)
    and the ball tilt estimate of 9.2(10) at radius 2s. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom InnerMetric InnerNorm
  MetricClosedBalls MeasureUP MeasureBasic MeasureSupport MeasureDensity MeasureDensityNullSets MeasurePushforward MeasureSplit.
From Allard Require Import AllardGrassmann AllardVarifolds AllardBesicovitchMeasures.
From Menne2010 Require Import ApproximationStatement MultilayerStatements.
From MK2 Require Import Section8TiltMeasures DecayCylinderBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCylinderTilt.
Variables (R : realType) (k l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation n := (k+l)%N.
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (V : set GB -> \bar R) (T : projection_grassmann R n k).
Variables (p : Hom (E n) (E k)) (q : Hom (E n) (E l)).
Local Notation mu := (varifold_weight V).
Local Notation tilt := (mk2_squared_tilt T V).
Local Notation B t := (@metric_closed_ball R (X n) 0 t).
Local Notation C s r := (menne_cylinder T 0 s r%:E).

Theorem mk2_9_7_cylinder_squared_tilt_upper (r s epsilon : R) :
  is_varifold V -> menne_3_14_projections T p q -> 0 < s <= r -> 0 < epsilon ->
  (forall z, measure_support mu z -> N n z <= 2*r -> N l (q z) <= (1/4)*N n z) ->
  (tilt (B (2*s)) <= ((((2:R)^+k * 2)^-1 * epsilon^+2) * (2*s)^+k)%:E)%E ->
  (tilt (C s r) < (epsilon^+2 * s^+k)%:E)%E.
Proof.
move=> is_V projections /[dup] s_range /andP[s0 _] epsilon0 height ball_tilt.
have [measure_V _] := is_V.
have measure_mu := measure_pushforward_is_measure pi measure_V.
have [_ [measure_tilt _]] := @mk2_section8_tilt_radon R n k T V is_V.
have null_support : tilt (~` measure_support mu) = 0%E.
  apply: (@measure_density_null_set R GB V _ measure_V _ _ (measure_with_density_laws _ _)).
  exact: (@allard_support_complement_null R n mu measure_mu).
have inside := @mk2_9_7_support_cylinder_control R k l T p q projections mu r s s_range height.
have cover : C s r `<=` (~` measure_support mu) `|` B (2*s).
  move=> z Cz; case: (pselect (measure_support mu z))=> [support_z | absent]; last by left.
  by right; exact: inside z (conj support_z Cz).
have bound := @measure_binary_cover R (X n) tilt measure_tilt (C s r) (~` measure_support mu) (B (2*s)) cover.
rewrite null_support add0e in bound.
apply: le_lt_trans (le_trans bound ball_tilt) _.
have power0 : 0 < (2:R)^+k := exprn_gt0 k (ltr0n R 2).
have simplification : (((2:R)^+k * 2)^-1 * epsilon^+2) * (2*s)^+k
    = (epsilon^+2 * s^+k)/2.
  rewrite exprMn invfM; field.
  by rewrite ?mulf_eq0 ?(gt_eqF power0) ?pnatr_eq0.
rewrite simplification lte_fin ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
exact: mulr_gt0 (exprn_gt0 2 epsilon0) (exprn_gt0 k s0).
Qed.

(** The numerical step of Lemma 9.7(f). Here [lower_mass] is the
    mass bound from 9.6(4), and [first_moment] and [second_moment]
    are the Hilbert and operator tilt integrals. *)
Theorem mk2_9_7_relative_first_tilt
    (epsilon lower_mass mass first_moment second_moment : R) :
  (0 < k)%N -> 0 < epsilon -> 0 < lower_mass -> lower_mass <= mass ->
  0 <= first_moment ->
  first_moment^+2 <= 2*k%:R*mass*second_moment ->
  second_moment <= (epsilon^+2/(8*k%:R))*lower_mass ->
  first_moment < epsilon*mass.
Proof.
move=> k0 epsilon0 lower0 mass_lower first0 compare second_bound.
have k_pos : (0:R) < k%:R by rewrite ltr0n.
have mass0 := lt_le_trans lower0 mass_lower.
have factor0 : 0 <= 2*k%:R*mass by rewrite !mulr_ge0 ?ler0n ?ltW.
have scaled := @ler_wpM2l R (2*k%:R*mass) factor0 _ _ second_bound.
have equal : (2*k%:R*mass)*((epsilon^+2/(8*k%:R))*lower_mass)
    = (epsilon^+2/4)*(mass*lower_mass).
  field; exact: lt0r_neq0 k_pos.
rewrite equal in scaled.
have replace := @ler_wpM2l R _ (divr_ge0 (sqr_ge0 epsilon) (ler0n R 4)) _ _
  (@ler_wpM2l R mass (ltW mass0) _ _ mass_lower).
have bound := le_trans compare (le_trans scaled replace).
have square : (epsilon^+2/4)*(mass*mass) = (epsilon*mass/2)^+2 by rewrite !expr2; field.
rewrite square in bound.
have product0 : 0 < epsilon*mass := mulr_gt0 epsilon0 mass0.
have half0 : 0 <= epsilon*mass/2 := divr_ge0 (ltW product0) (ler0n R 2).
have half_bound : first_moment <= epsilon*mass/2.
  by rewrite -(ler_pXn2r (_ : (0<2)%N)) ?nnegrE.
apply: le_lt_trans half_bound _.
by rewrite ltr_pdivrMr ?ltr0n // mulr_natr mulr2n ltrDl.
Qed.

End DecayCylinderTilt.
