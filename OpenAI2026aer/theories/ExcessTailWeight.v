(** OpenAI (2026), Lemma 5.2. The Gaussian tail at twice the scale. *)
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

Section ExcessTailWeight.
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
Local Notation G2 := (@aer_gaussian R X x (2*s) m).
Local Notation tail := ((5*2^+m)*E (-(T^+2/8))).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (@real_power R (2*pi) (-(m%:R/2))).
Hypotheses (tn : 0 <= T) (sp : 0 < s) (room : T*s <= r)
  (cut : aer_chart_cutoff x K r f eta df).

(** Source for [aer_excess_quadratic_tail]: blueprint eq:ex:bank.
    This estimate is uniform as s decreases to zero. The
    charge at twice the current scale pays for the tail. *)
Theorem aer_excess_quadratic_tail y :
    T*s <= mdist x y -> G y * (1+(mdist x y/s)^+2) <= tail*G2 y.
Proof.
move=> far.
apply: (le_trans (aer_gaussian_quadratic_tail m sp (mdist_ge0 x y) (lexx _))).
have eqn : (mdist x y/(2*s))^+2/2 = (mdist x y/s)^+2/8.
  by field; rewrite (gt_eqF sp).
have le : E (-((mdist x y/s)^+2/4)) <=
    E (-(T^+2/8))*E (-((mdist x y/(2*s))^+2/2)).
  rewrite -(real_exponential_add laws) eqn real_exponential_order.
  have hi : T <= mdist x y/s by rewrite ler_pdivlMr.
  by have := lerXn2r 2 tn (le_trans tn hi) hi; lra.
have hp : 0 < Z*(s^+m)^-1 := aer_gaussian_prefactor_positive m sp.
apply: (le_trans (ler_wpM2l (ltW hp) (ler_wpM2l (ler0n R 5) le))).
rewrite /aer_gaussian [(2*s)^+m]exprMn.
rewrite le_eqVlt; apply/orP; left; apply/eqP.
by field; rewrite ?(gt_eqF (exprn_gt0 m sp)) ?(gt_eqF (exprn_gt0 m (ltr0n R 2))).
Qed.

(** Source for [aer_excess_bulk]: blueprint eq:ex:bank.
    Retain the cut-off on the first term. *)
Lemma aer_excess_bulk y :
    W f y <= (1+T^+2)*aer_local_gaussian x s f y + tail*G2 y.
Proof.
have pos := ltW (aer_gaussian_positive x m sp y).
have fp := mulr_ge0 (andP (aer_cutoff_values cut y)).1 pos.
rewrite /aer_gaussian_weight (aer_gaussian_direction_norm x y sp).
case: (ltP (mdist x y) (T*s))=> dist; last first.
- have inc : tail*G2 y <= (1+T^+2)*aer_local_gaussian x s f y + tail*G2 y.
    by rewrite lerDr; exact (mulr_ge0 (addr_ge0 ler01 (sqr_ge0 T)) fp).
  apply: (le_trans _ inc).
  apply: (le_trans _ (@aer_excess_quadratic_tail y dist)).
  exact (ler_wpM2r (addr_ge0 ler01 (sqr_ge0 _))
    (ler_piMl pos (andP (aer_cutoff_values cut y)).2)).
have le : mdist x y/s <= T by rewrite ler_pdivrMr ?ltW.
have sn := divr_ge0 (mdist_ge0 x y) (ltW sp).
rewrite [leLHS]mulrC.
have up := ler_wpM2r fp (lerD (lexx (1:R)) (lerXn2r 2 sn tn le)).
apply: (le_trans up); rewrite lerDl.
have gp := ltW (aer_gaussian_positive x m (mulr_gt0 (ltr0n R 2) sp) y).
exact (mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 5) (exprn_ge0 m (ler0n R 2)))
  (ltW (real_exponential_positive laws _))) gp).
Qed.

(** Source for [aer_excess_edge]: blueprint eq:ex:bank.
    The whole derivative term is a tail on this interval. *)
Lemma aer_excess_edge C y :
    0 <= C -> eta y <= C -> W eta y <= C*(tail*G2 y).
Proof.
move=> cn cap.
case: (ltP (mdist x y) (T*s))=> dist.
- rewrite /aer_gaussian_weight /aer_local_gaussian
    (aer_cutoff_inside cut (lt_le_trans dist room)).2 !mul0r.
  have gp := ltW (aer_gaussian_positive x m (mulr_gt0 (ltr0n R 2) sp) y).
  exact (mulr_ge0 cn (mulr_ge0 (mulr_ge0 (mulr_ge0 (ler0n R 5) (exprn_ge0 m (ler0n R 2)))
    (ltW (real_exponential_positive laws _))) gp)).
rewrite /aer_gaussian_weight /aer_local_gaussian
  (aer_gaussian_direction_norm x y sp) -mulrA.
exact (ler_pM (aer_cutoff_positive cut y)
  (mulr_ge0 (ltW (aer_gaussian_positive x m sp y)) (addr_ge0 ler01 (sqr_ge0 _)))
  cap (@aer_excess_quadratic_tail y dist)).
Qed.
End ExcessTailWeight.
