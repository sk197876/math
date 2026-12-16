(** OpenAI (2026), Lemma 4.2. The estimate on each translate
    of the Gaussian in the periodic convolution. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP.
From OpenAI2026aer Require Import GaussianKernel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section LocalisationImage.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation G s := (@aer_gaussian R V 0 s n).
Local Notation d u := (mdist (0 : X) u).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (@real_power R (2*pi) (-(n%:R/2))).

(** Source for [aer_localisation_image]: blueprint ct:localization.
    Compare the distant terms with the Gaussian of scale l.
    After dilation this Gaussian has unit scale and unit period. *)
Lemma aer_localisation_image (l a s : R) (u : X) :
  0 < s -> 2*s <= l -> 0 <= a -> a <= d u ->
  G s u <= ((s^+n)^-1 * E (-((a/s)^+2/4))) * G 1 (l^-1 *: u).
Proof.
move=> sp ls ap au.
have lp : 0 < l by lra.
have du := le_trans ap au.
have proj : d (l^-1 *: u) = d u / l.
  by rewrite !inner_metric_distanceE !sub0r !inner_normN inner_normZ
    gtr0_norm ?invr_gt0 // mulrC.
have slope : 2 * (d u / l) <= d u / s.
  rewrite [2*(_/_)]mulrA ler_pdivrMr //.
  rewrite [d u/s * l]mulrAC ler_pdivlMr //.
  by nra.
have near : a/s <= d u/s.
  exact (ler_wpM2r (ltac:(by rewrite invr_ge0 ltW) : 0 <= s^-1) au).
have ep : 0 <= a/s by rewrite divr_ge0 // ltW.
have vp : 0 <= d u/l by rewrite divr_ge0 // ltW.
have decay : E (-((d u/s)^+2/2)) <=
    E (-((a/s)^+2/4)) * E (-((d u/l)^+2/2)).
  rewrite -(real_exponential_add laws) real_exponential_order.
  have first := lerXn2r 2 ep (le_trans ep near) near.
  have last := lerXn2r 2 (ltac:(by lra) : 0 <= 2*(d u/l)) (le_trans ep near) slope.
  by nra.
have pos : 0 <= Z * (s^+n)^-1.
  have ip : 0 <= (s^+n)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
  exact (mulr_ge0 (real_power_nonnegative _ _) ip).
rewrite /aer_gaussian proj expr1n invr1 !mulr1.
apply: (le_trans (ler_wpM2l pos decay)).
have eqn (v w : R) : Z * (s^+n)^-1 * (v*w) = ((s^+n)^-1*v) * (Z*w) by ring.
by rewrite eqn.
Qed.

(** Source for [aer_localisation_oscillation]: blueprint
    eq:ct:localized-source. The factor C in the estimate of the
    signed measure is included before the sum over translates. *)
Lemma aer_localisation_oscillation (l r s b e C v : R) (u : X) :
  0 < r -> 0 < s -> 2*s <= l -> 0 < b -> 0 < e -> 0 <= C ->
  C*b <= 1/4 -> 0 <= v -> v <= 1 -> v <= d u/r ->
  C*v*G s u <= e/4*G s u +
    (C*((s^+n)^-1 * E (-((b*e*(r/s))^+2/4)))) * G 1 (l^-1 *: u).
Proof.
move=> rp sp ls bp ep cp small vp v1 lip.
have gp := ltW (@aer_gaussian_positive R V 0 s n sp u).
have ap : 0 <= b*e*r by rewrite !mulr_ge0 ?ltW.
case: (leP (d u) (b*e*r))=> [close|far].
- apply: (le_trans (y := e/4 * G s u)); last first.
    rewrite lerDl.
    apply: mulr_ge0; last exact (ltW (@aer_gaussian_positive R V 0 1 n ltr01 _)).
    apply: mulr_ge0=> //; apply: mulr_ge0; last exact (ltW (real_exponential_positive laws _)).
    by rewrite invr_ge0 exprn_ge0 // ltW.
  apply: (ler_wpM2r gp).
  have le : v <= b*e.
    by apply: le_trans lip _; rewrite ler_pdivrMr.
  apply: le_trans (ler_wpM2l cp le) _.
  rewrite mulrA.
  have := ler_wpM2r (ltW ep) small.
  by rewrite mul1r [e/4]mulrC.
apply: (le_trans (y := C*((s^+n)^-1 * E (-((b*e*(r/s))^+2/4))) * G 1 (l^-1 *: u)));
  last by rewrite lerDr; apply: mulr_ge0=> //; lra.
have le : C*v <= C by rewrite -[leRHS]mulr1; exact (ler_wpM2l cp v1).
apply: (le_trans (ler_wpM2r gp le)).
have bound := @aer_localisation_image l (b*e*r) s u sp ls ap (ltW far).
rewrite -[b*e*r/s]mulrA in bound.
rewrite -[C*_ * G 1 _]mulrA; exact (ler_wpM2l cp bound).
Qed.
End LocalisationImage.
