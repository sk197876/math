(** Kolasiński, Corollary 9.4. Projection bounds the base measure
    of each tilt superlevel set by its Hausdorff measure. Integrating
    these inequalities gives the comparison of the positive moments. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  EuclideanLebesgueDimensions EuclideanHausdorffLebesgue HausdorffMeasure HausdorffLipschitzImages LipschitzUP
  MeasureUP MeasureBasic MeasureRestriction MeasureSplit CountablyMeasurableUP
  RealPower MeasureIntegralUP SummableRealFunctionUP.
From MK2 Require Import ComparisonDistributionIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonProjectedIntegral.
Variables (R : realType) (k n : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation L := (@euclidean_lebesgue_measure R k).
Local Notation H := (@hausdorff_measure R (X n) k).
Variables (A : set (X k)) (C : set (X n)) (p : X n -> X k).
Variables (f : X k -> R) (g : X n -> R).
Local Notation mu := (measure_restrict L A).
Local Notation nu := (measure_restrict H C).
Local Notation level f t := [set x | t < f x].

Theorem mk2_9_4_projected_moment_comparison (r : R) a b :
  0 < r -> is_metric_lipschitz_bound setT p 1 ->
  measure_countably_measurable mu setT -> measure_countably_measurable nu setT ->
  (forall x, 0 <= f x) -> (forall z, 0 <= g z) ->
  (forall t, measure_measurable mu (level f t)) -> (forall t, measure_measurable nu (level g t)) ->
  (forall t, 0 < t -> L ((A `&` level f t) `\` (p @` (C `&` level g t))) = 0%E) ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (f x) r)) a ->
  is_measure_integral nu (real_total_integrand (fun z => real_power (g z) r)) b -> (a <= b)%E.
Proof.
move=> r0 lip measure_count_mu measure_count_nu f0 g0 measured_f measured_g inclusion I_f I_g.
have measure_L := euclidean_lebesgue_is_measure R k.
have measure_H := @hausdorff_measure_is_measure R (X n) k.
have measure_mu := measure_restrict_is_measure measure_L A.
have measure_nu := measure_restrict_is_measure measure_H C.
have base_level (Y : Type) (u : Y -> R) t : (forall x, 0 <= u x) -> 0 <= t ->
    level (fun x => real_power (u x) r) t = level u (real_power t r^-1).
  move=> u0 t0; apply/seteqP; split=> x.
  - by rewrite /mkset /= !ltNge (real_power_le_root (u0 x) t0 r0).
  by rewrite /mkset /= !ltNge (real_power_le_root (u0 x) t0 r0).
have f_levels t : measure_measurable mu (level (fun x => real_power (f x) r) t).
  case: (lerP 0 t)=> [t0|tneg]; first by rewrite (@base_level (X k) f t f0 t0); exact: measured_f.
  have -> : level (fun x => real_power (f x) r) t = setT.
    apply/seteqP; split=> // x _.
    exact: lt_le_trans tneg (real_power_nonnegative (f x) r).
  exact: measure_measurable_whole.
have g_levels t : measure_measurable nu (level (fun x => real_power (g x) r) t).
  case: (lerP 0 t)=> [t0|tneg]; first by rewrite (@base_level (X n) g t g0 t0); exact: measured_g.
  have -> : level (fun x => real_power (g x) r) t = setT.
    apply/seteqP; split=> // x _.
    exact: lt_le_trans tneg (real_power_nonnegative (g x) r).
  exact: measure_measurable_whole.
apply: (@mk2_9_4_integral_comparison_from_superlevels R (X k) (X n) mu nu
  (fun x => real_power (f x) r) (fun x => real_power (g x) r) a b
  measure_mu measure_nu measure_count_mu measure_count_nu
  (fun x => real_power_nonnegative (f x) r) (fun x => real_power_nonnegative (g x) r)
  f_levels g_levels I_f I_g).
move=> t t0.
rewrite (@base_level (X k) f t f0 (ltW t0)) (@base_level (X n) g t g0 (ltW t0)) /measure_restrict.
pose tau := real_power t r^-1.
have positive_tau : 0 < tau := @real_power_strictly_positive R t r^-1 t0.
pose high := C `&` level g tau.
pose image := p @` high.
pose omitted := (A `&` level f tau) `\` image.
have covers : A `&` level f tau `<=` image `|` omitted.
  by move=> x lhs; case: (pselect (image x))=> [in_image|outside]; [left|right; split].
have bound := @measure_binary_cover R (X k) L measure_L (A `&` level f tau) image omitted covers.
rewrite (inclusion tau positive_tau) adde0 in bound.
apply: le_trans bound _.
rewrite -(euclidean_hausdorff_spherical_lebesgue image).1.
have projection_bound := @hausdorff_lipschitz_image_bound R (X n) (X k) p 1 k lip high.
by rewrite expr1n mul1e in projection_bound.
Qed.

End ComparisonProjectedIntegral.
