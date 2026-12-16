(** OpenAI (2026), Section 5.3.
    A continuous majorant at twice the Gaussian radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP RealMetricBackground
  InnerMetric InnerNorm GrassmannAbbreviations EuclideanInnerProduct Hom.
From OpenAI2026aer Require Import SignedExcessRates SeparationScale SeparationGrowth
  SeparationEnvelope GaussianKernel GaussianField GaussianCutoff GaussianTail
  NearHitDecay NearHitTail ExcessTailWeight GaussianProbes.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section ExcessChartTail.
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


(** Source for [aer_excess_outer_weight]: blueprint
    eq:ex:rough-height. Retain the original cut-off to
    evaluate the projected mass on the same patch. *)
Definition aer_excess_outer_weight y :=
  tail*aer_local_gaussian x (2*s) f y.

(** Source for [aer_excess_outer_positive]: blueprint
    eq:ex:moment-derivative. *)
Lemma aer_excess_outer_positive y : 0 <= aer_excess_outer_weight y.
Proof.
have pos := ltW (aer_gaussian_positive x m (mulr_gt0 (ltr0n R 2) sp) y).
apply: (mulr_ge0 _ (mulr_ge0 (andP (aer_cutoff_values cut _)).1 pos)).
exact (mulr_ge0 (mulr_ge0 (ler0n R 5) (exprn_ge0 m (ler0n R 2)))
  (ltW (real_exponential_positive laws _))).
Qed.

(** Source for [aer_excess_outer_tail]: blueprint eq:ex:rough-height
    and eq:ex:moment-derivative. Outside the ball of radius Ts
    the majorant dominates the whole quadratic Gaussian. *)
Theorem aer_excess_outer_tail y :
    T*s <= mdist x y -> W f y <= aer_excess_outer_weight y.
Proof.
move=> far.
have le := @aer_excess_quadratic_tail R m x T s tn sp y far.
rewrite /aer_gaussian_weight /aer_excess_outer_weight /aer_local_gaussian
  (aer_gaussian_direction_norm x y sp) -mulrA [tail*(_*_)]mulrCA.
exact (ler_wpM2l (andP (aer_cutoff_values cut _)).1 le).
Qed.
End ExcessChartTail.
