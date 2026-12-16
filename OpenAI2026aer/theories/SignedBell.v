(** OpenAI (2026), Lemma 5.3. A compactly supported test for Proposition 4.3. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP MetricClosedBalls.
From OpenAI2026aer Require Import GaussianKernel GaussianRadius GaussianTail
  InwardTent InwardSignedWeight ContactOscillation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedBell.
Variables (R : realType) (X : metricType R) (m : nat).
Variables (x : X) (s b : R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (pow (2* pi) (-(m%:R/2))).
Local Notation A := (Z*(s^+m)^-1).
Local Notation bell u := (E (-(u^+2/2))).
Local Notation f y := (bell (mdist x y/s)).
Local Notation G := (@aer_gaussian R X x s m).
Local Notation G2 := (@aer_gaussian R X x (2* s) m).
Local Notation D := (4* E 1).
Local Notation H := (D*(b/s)).
Local Notation cut := (bell (b/s)).
Local Notation w y := (Num.max 0 (f y-cut)/H).

(** Source for [aer_signed_bell_range]: blueprint
    eq:ct:q-gradient. The normalised exponential has
    supremum one. *)
Lemma aer_signed_bell_range (t : R) : 0 <= bell t <= 1.
Proof.
apply/andP; split; first exact (ltW (real_exponential_positive laws _)).
rewrite -[leRHS](real_exponential_zero laws) real_exponential_order oppr_le0.
exact (divr_ge0 (sqr_ge0 t) (ler0n R 2)).
Qed.

(** Source for [aer_signed_bell_change]: blueprint
    eq:ct:q-gradient. For distances greater than the
    scale use the bound for the values. *)
Lemma aer_signed_bell_change (u v r : R) :
  0 <= u -> 0 <= v -> 0 <= r -> `|u-v| <= r ->
  `|bell u-bell v| <= D* r.
Proof.
move=> un vn rn dif.
case: (leP r 1)=> r1.
- apply: (le_trans (@aer_contact_bell_oscillation R u v r un vn rn r1 dif)).
  apply: (ler_piMr _ (andP (aer_signed_bell_range (u/2))).2).
  exact (mulr_ge0 (mulr_ge0 (ler0n R 4)
    (ltW (real_exponential_positive laws 1))) rn).
have /andP[up um] := aer_signed_bell_range u.
have /andP[vp vm] := aer_signed_bell_range v.
have ep := real_exponential_tangent laws 1.
have d1 : 1 <= D by lra.
have le : 1 <= D* r := le_trans (ltW r1) (ler_peMl rn d1).
by apply: (le_trans _ le); rewrite ler_norml; apply/andP; split; lra.
Qed.

Hypotheses (sp : 0 < s) (sb : s <= b).

(** Source for [aer_signed_bell_test]: blueprint
    eq:ct:separated-estimate and eq:ex:threshold-cells.
    Subtract the value on the boundary of the ball
    and take the positive part. *)
Theorem aer_signed_bell_test :
    0 < H /\ @aer_inward_signed_weight R X x b (fun y => w y).
Proof.
have ep := real_exponential_tangent laws 1.
have d1 : 1 <= D by lra.
have bp := lt_le_trans sp sb.
have h1 : 1 <= H.
  apply: (le_trans _ (ler_peMl (divr_ge0 (ltW bp) (ltW sp)) d1)).
  by rewrite ler_pdivlMr // mul1r.
have hp := lt_le_trans ltr01 h1.
split=> //; constructor.
- move=> y; apply/andP; split.
  + apply: (divr_ge0 _ (ltW hp)); by rewrite le_max lexx.
  rewrite ler_pdivrMr // mul1r ge_max; apply/andP; split; first exact (ltW hp).
  have := (andP (aer_signed_bell_range (mdist x y/s))).2.
  have := (andP (aer_signed_bell_range (b/s))).1.
  by lra.
- move=> y z.
  have le := aer_signed_bell_change
    (divr_ge0 (mdist_ge0 x y) (ltW sp))
    (divr_ge0 (mdist_ge0 x z) (ltW sp))
    (divr_ge0 (mdist_ge0 y z) (ltW sp))
    (@aer_gaussian_distance_change R X x s sp y z).
  have tmp := aer_inward_max_difference 0 (f y-cut) (f z-cut).
  have eqn : f y-cut-(f z-cut) = f y-f z by ring.
  rewrite eqn in tmp.
  rewrite -mulrBl normrM normfV (ger0_norm (ltW hp)) mulrAC ler_pdivrMr //.
  apply: (le_trans (ler_wpM2r (ltW bp) (le_trans tmp le))).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
move=> y by0.
have le : b/s <= mdist x y/s by rewrite ler_pM2r ?invr_gt0.
have sn := divr_ge0 (ltW bp) (ltW sp).
have high : f y <= cut.
  by rewrite real_exponential_order lerN2 ler_pM2r //
    (lerXn2r 2 sn (le_trans sn le) le).
by rewrite max_l ?mul0r // subr_le0.
Qed.
End SignedBell.
