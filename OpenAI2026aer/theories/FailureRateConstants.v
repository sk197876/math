(** OpenAI (2026), Lemma 7.2. Uniform smallness for propagation of the height bound. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology ring lra.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve
  RealExponentialUP RealExponentialSealed RealExponentialLaws.
From OpenAI2026aer Require Import InwardCalculus InwardBarrier FrequencyBounds
  RadialDifferentiation FailurePassage FailureChain DescentExponent.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm InnerConvex InnerMidpointParallelogram InnerClosedBallConvex MetricClosedBalls.
From OpenAI2026aer Require Import FailureChain FailureDisk FailureRateRadii
  FailureRadialLengths FailureRadialPrices FailureSignedSize FailureRadialScalar
  FitPairAnchor FailurePassage.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureRateConstants.
Variables (R : realType) (m n Q j : nat) (k C A B V t0 v : R).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space ip).
Local Notation ball := (@metric_closed_ball R X).
Local Notation delta := ((1:R)/4096).
Local Notation alpha := (delta/1024).
Local Notation price := (@aer_failure_radial_constant R m).

(** Source for [aer_failure_rate_constants]: blueprint ce:failed,
    eq:ce:limitfrequency. The order of choice is the bound for
    the two endpoint estimates, the gain on the whole disc, the
    tolerance in the radial inequalities and finally the scale. *)
Definition aer_failure_rate_constants (eps e u u1 L : R) :=
  [ /\ A/alpha^+m <= L, B/alpha^+m <= L, price <= L,
    @aer_failure_radial_rule R m n k C A V alpha eps e u &
    @aer_failure_signed_size R m Q j A t0 e u1 /\
    forall y ell Z t, 0 < ell -> 0 < t ->
      @aer_failure_link R m m%:R (8*1024) L (ball y (66* ell)) Z (delta* ell) (eps* t) t ->
      (exists x, ball y (66* ell) x /\ v* t <= Z x) ->
      forall w, ball y (30* ell) w -> eps* t <= Z w ].

(** Source for [aer_failure_rate_constants_make]: blueprint
    ce:failed, eq:ce:limitfrequency and eq:ce:limitsign. *)
Theorem aer_failure_rate_constants_make :
    1 <= k -> 0 < C -> 1 <= A -> 0 <= V -> (0 < j)%N -> 0 < v ->
    exists eps e u u1 L, [ /\ 0 < eps, 0 < u, 0 < u1 &
      aer_failure_rate_constants eps e u u1 L ].
Proof.
move=> kp cp a1 vn jp vp.
pose L := Num.max price (Num.max (A/alpha^+m) (B/alpha^+m)).
have ls : price <= L /\ A/alpha^+m <= L /\ B/alpha^+m <= L.
  split; first by rewrite /L le_max lexx.
  by split; rewrite /L !le_max lexx ?orbT.
have large := le_trans (ler1n R 2) (le_trans (@aer_failure_radial_constant_ge R m) ls.1).
have dp := (@aer_failure_radial_relatives R).1.
have [eps [ep disk]] := @aer_failure_disk R m m%:R (8*1024) L v delta
  (ler0n R m) (@aer_failure_rate_ratio R) large vp dp.
have [e [u [pos [up rule]]]] := @aer_failure_radial_scalar R m n k C A V alpha eps
  kp cp a1 vn (@aer_failure_radial_fraction R) ep.
have [u1 [u1p sig0]] := @aer_failure_signed_size_make R m Q j A t0 e jp a1 pos.
exists eps,e,u,u1,L; split=> //.
split; [exact ls.2.1 | exact ls.2.2 | exact ls.1 | exact rule | split; first exact sig0].
move=> y ell Z t lp tp.
exact (@disk y ell Z (eps* t) t lp tp (le_refl _)).
Qed.
End FailureRateConstants.
