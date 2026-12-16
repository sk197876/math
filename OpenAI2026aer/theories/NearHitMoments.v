(** OpenAI (2026), Proposition 4.3. The two weights in the error
    terms of the Gaussian identity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP RealMetricBackground
  InnerMetric InnerNorm GrassmannAbbreviations EuclideanInnerProduct Hom.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationEnvelope GaussianKernel GaussianField GaussianCutoff GaussianTail
  NearHitDecay NearHitTail.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section NearHitMoments.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation pow := (@real_power R).


Variable m : nat.
Local Notation V := (R_n R m).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Variables (x : X) (T s r : R) (K : set X) (f eta : X -> R)
  (df : V -> Hom V R^o).
Local Notation G := (@aer_gaussian R X x s m).
Local Notation W := (aer_gaussian_weight x s).
Local Notation tail := (@aer_gaussian_tail R m (T*s) s).
Hypotheses (t1 : 1 <= T) (sp : 0 < s) (room : T*s <= r)
  (cut : aer_chart_cutoff x K r f eta df).
Let tn := le_trans ler01 t1.
Let hn := mulr_ge0 tn (ltW sp).

(** Source for [aer_near_hit_bulk_weight]: blueprint
    eq:ct:nearhit-bank. Retain the Gaussian itself on the
    ball of radius Ts. *)
Lemma aer_near_hit_bulk_weight (y : X) :
  W f y <= (1+T^+2)*G y + tail.
Proof.
have pos := ltW (aer_gaussian_positive x m sp y).
have fp := ltW (aer_gaussian_tail_positive m (T*s) sp).
rewrite /aer_gaussian_weight /aer_local_gaussian
  (aer_gaussian_direction_norm x y sp).
apply: (le_trans (ler_wpM2r (addr_ge0 ler01 (sqr_ge0 _))
  (ler_piMl pos (andP (aer_cutoff_values cut y)).2))).
case: (ltP (mdist x y) (T*s))=> dist; last first.
- apply: (le_trans (aer_gaussian_quadratic_tail m sp hn dist)).
  by rewrite lerDr mulr_ge0 ?addr_ge0 ?ler01 ?sqr_ge0.
have le : mdist x y/s <= T by rewrite ler_pdivrMr ?ltW.
have sn := divr_ge0 (mdist_ge0 x y) (ltW sp).
rewrite [leLHS]mulrC.
have up := ler_wpM2r pos (lerD (lexx (1:R)) (lerXn2r 2 sn tn le)).
by apply: (le_trans up); rewrite lerDl.
Qed.

(** Source for [aer_near_hit_edge_weight]: blueprint
    eq:ct:nearhit-bank. The differential is supported outside
    the working ball. *)
Lemma aer_near_hit_edge_weight (C : R) (y : X) :
  E (-T) <= r -> 0 <= C -> eta y <= C/r ->
  W eta y <= C*E T*tail.
Proof.
move=> low cn cap.
have np := ltW (aer_gaussian_tail_positive m (T*s) sp).
case: (ltP (mdist x y) (T*s))=> dist.
- rewrite /aer_gaussian_weight /aer_local_gaussian
    (aer_cutoff_inside cut (lt_le_trans dist room)).2 !mul0r.
  exact (mulr_ge0 (mulr_ge0 cn (ltW (real_exponential_positive laws _))) np).
rewrite /aer_gaussian_weight /aer_local_gaussian
  (aer_gaussian_direction_norm x y sp) -mulrA.
have bound := le_trans cap (ler_wpM2l cn (aer_near_hit_inverse low)).
exact (ler_pM (aer_cutoff_positive cut y)
  (mulr_ge0 (ltW (aer_gaussian_positive x m sp y)) (addr_ge0 ler01 (sqr_ge0 _)))
  bound (aer_gaussian_quadratic_tail m sp hn dist)).
Qed.
End NearHitMoments.
