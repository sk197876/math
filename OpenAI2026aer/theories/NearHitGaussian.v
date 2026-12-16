(** OpenAI (2026), Proposition 4.3. Control of the scale
    derivative by the Gaussian at twice the scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import CoveringFamilyUP MetricClosedBalls RealExponentialUP
  RealExponentialSealed RealExponentialLaws RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP RealPowerContinuity.
From OpenAI2026aer Require Import ExponentialRemainder GaussianKernel GaussianDifferentiation GaussianTail.


Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NearHitGaussian.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

Variable m : nat.

(** Source for [aer_near_hit_factor]: blueprint ct:separated,
    after eq:ct:nearhit-bank. The factor depends only on the
    dimension and includes the change of normalisation. *)
Definition aer_near_hit_factor : R := (1+m%:R)*(5*2^+m).

(** Source for [aer_near_hit_factor_positive]: blueprint
    ct:separated, after eq:ct:nearhit-bank. *)
Lemma aer_near_hit_factor_positive : 0 < aer_near_hit_factor.
Proof.
have mn := ler0n R m.
have hp : (0 : R) < 1+m%:R by lra.
exact (mulr_gt0 hp (mulr_gt0 (ltr0n R 5) (exprn_gt0 m (ltr0n R 2)))).
Qed.

Variables (X : metricType R) (x : X) (s : R).
Local Notation G t := (@aer_gaussian R X x t m).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (@real_power R (2*pi) (-(m%:R/2))).
Hypothesis sp : 0 < s.

(** Source for [aer_near_hit_gaussian]: blueprint
    ct:separated, after eq:ct:nearhit-bank. *)
Lemma aer_near_hit_gaussian y :
  @aer_gaussian_tail R m (mdist x y) s <= (5*2^+m) * G (2*s) y.
Proof.
have eqn : (mdist x y/(2*s))^+2/2 = (mdist x y/s)^+2/8.
  by field; rewrite (gt_eqF sp).
have le : E (-((mdist x y/s)^+2/4)) <= E (-((mdist x y/(2*s))^+2/2)).
  rewrite eqn real_exponential_order.
  have := sqr_ge0 (mdist x y/s); lra.
have hp : 0 < Z*(s^+m)^-1 := aer_gaussian_prefactor_positive m sp.
apply: (le_trans (ler_wpM2l (ltW hp) (ler_wpM2l (ler0n R 5) le))).
rewrite /aer_gaussian [(2*s)^+m]exprMn.
rewrite le_eqVlt; apply/orP; left; apply/eqP.
by field; rewrite ?(gt_eqF (exprn_gt0 m sp)) ?(gt_eqF (exprn_gt0 m (ltr0n R 2))).
Qed.

(** Source for [aer_near_hit_scale_bound]: blueprint
    ct:separated, after eq:ct:nearhit-bank. This estimate
    applies also to the fixed multiplier of the far tilt. *)
Theorem aer_near_hit_scale_bound y :
  `|@aer_gaussian_rate R X x m s y| <= aer_near_hit_factor * G (2*s) y.
Proof.
have hi := aer_gaussian_rate_tail m sp (mdist_ge0 x y) (lexx _).
apply: (le_trans hi).
rewrite /aer_near_hit_factor -mulrA.
exact (ler_wpM2l (addr_ge0 ler01 (ler0n R m)) (aer_near_hit_gaussian y)).
Qed.
End NearHitGaussian.
