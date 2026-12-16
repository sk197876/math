(** OpenAI (2026), Lemma 7.2. The distance error in the pairing. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  RealPowerSuccessor RealPowerContinuity RealPowerNaturalHausdorff RealPowerDivision
  RealPowerExponentOrder.
From OpenAI2026aer Require Import IntegralCauchy.

From Federer Require Import MeasureRestriction RealTotalCharacteristicBounds.
From OpenAI2026aer Require Import MeanHeightAverage FluxMomentRoot FluxMomentScale.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitMoment.
Variable R : realType.
Local Notation pow := (@real_power R).

(** Source for [aer_failure_split_young]: blueprint ce:failed.
    Divide at the prescribed height t. Below it use t,
    above it compare with the higher power. *)
Lemma aer_failure_split_young (p t x : R) :
    1 <= p -> 0 < t -> 0 <= x ->
    x+3*t <= 4*t + (t/pow t p)*pow x p.
Proof.
move=> p1 tp xn.
case: (leP x t)=> xt.
- have nn := mulr_ge0 (divr_ge0 (ltW tp) (real_power_nonnegative t p))
    (real_power_nonnegative x p).
  by lra.
have low : 1 <= x/t by rewrite ler_pdivlMr // mul1r; exact (ltW xt).
have bd := real_power_exponent_order_above_one low p1.
rewrite (real_power_one_exponent (le_trans ler01 low))
  (real_power_division p xn tp) in bd.
have cmp := ler_wpM2r (ltW tp) bd.
rewrite divfK ?lt0r_neq0 // in cmp.
rewrite [t/pow t p]mulrC [(_^-1*t)*_]mulrAC
  [(pow t p)^-1*pow x p]mulrC.
by lra.
Qed.

(** Source for [aer_failure_split_average]: blueprint
    eq:lt:config-moment and ce:failed. The Lp estimate
    pays for the excess over the threshold t. *)
Lemma aer_failure_split_average (p t r C d w : R) (m : nat) :
    0 < p -> 0 < t -> 0 < r -> 0 <= w ->
    pow ((r^+m)^-1*w) p^-1 <= C*r*Num.sqrt d ->
    C*r*Num.sqrt d <= t ->
    t/pow t p*w <= t*r^+m.
Proof.
move=> pp tp rp wn root cap.
have [rn high] := aer_flux_moment_root wn pp rp root.
have bound := le_trans high (ler_wpM2r (ltW (exprn_gt0 m rp)) (real_power_monotone rn cap pp)).
have pp0 := real_power_strictly_positive p tp.
apply: (le_trans (ler_wpM2l (ltW (divr_gt0 tp pp0)) bound)).
by rewrite mulrA divfK ?lt0r_neq0.
Qed.

Variables (X : choiceType) (mu : set X -> \bar R) (A : set X).
Local Notation cut := (measure_restrict mu A).
Local Notation int f a := (is_measure_integral cut (real_total_integrand f) a%:E).

(** Source for [aer_failure_split_moment]: blueprint ce:failed
    and eq:ce:moment. Keep the signed integral of the pairing
    while estimating the nonnegative errors. *)
Theorem aer_failure_split_moment (p t r C d w h v a : R)
    (m : nat) (f g : X -> R) :
    is_measure mu -> measure_measurable mu A -> mu A = v%:E ->
    int g a -> int (fun x => pow (f x) p) w ->
    0 < p -> 0 < t -> 0 < r -> 0 <= w -> 0 <= h ->
    pow ((r^+m)^-1*w) p^-1 <= C*r*Num.sqrt d ->
    C*r*Num.sqrt d <= t ->
    exists b, int (fun x => 2*(g x+h*(4*t+t/pow t p*pow (f x) p))) b /\
      b <= 2*(a+h*(4*t*v+t*r^+m)).
Proof.
move=> mm ma mass first power pp tp rp wn hn root cap.
have mc := measure_restrict_is_measure mm A.
have fin : mu A \is a fin_num by rewrite mass fin_numE.
have nn := ltW (mulr_gt0 (ltr0n R 4) tp).
have ci := aer_restricted_constant mm ma nn fin.
rewrite mass /= in ci.
have second := real_total_integral_add mc ci (real_total_integral_scale mc (t/pow t p) power).
have all := real_total_integral_scale mc 2
  (real_total_integral_add mc first (real_total_integral_scale mc h second)).
eexists; split; first exact all.
apply: (ler_wpM2l (ler0n R 2)); rewrite lerD2l.
apply: (ler_wpM2l hn); rewrite lerD2l.
exact (aer_failure_split_average pp tp rp wn root cap).
Qed.
End FailureSplitMoment.
