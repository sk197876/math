(** OpenAI (2026), Lemma 7.2. Radial tests on the chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  RealMetricBackground MetricClosedBalls HausdorffMeasure HausdorffRestrictedLipschitz
  LipschitzUP BorelRegularMeasureUP TopologicalBorel MeasureIntegralUP
  SummableRealFunctionUP PartialFunctionBasic RealSubsetIntegralGraph RestrictedIntegralIdentity
  ExtendedRealOrderTopology MeasureSubsetIntegral BorelFunctionUP FiniteDominatedNonnegativeIntegral.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerNormInequalities RealNormUP HilbertFormCompactness MetricClosedBalls
  EuclideanHausdorffLebesgue EuclideanClosedBallVolume EuclideanBallVolume.
From OpenAI2026aer Require Import RadialKernel RadialWeights InwardCollarDepth InwardSignedWeight FailureDepth .
From Federer Require Import CubicalRetractionIntegralWeight.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Section FailureRadialWeight.
Variables (R : realType) (X : metricType R).
Variables (rho : X -> R) (z : X) (r s a : R).
Hypotheses (rp : 0 < r) (sp : 0 < s) (ap : 0 < a <= 1)
  (wide : 2* r <= s) (price : 16* a* s <= r)
  (nn : forall x, 0 <= rho x)
  (lower : forall x, mdist z x <= 2* rho x)
  (upper : forall x y, mdist z x <= 4* r -> mdist z y <= 4* r ->
    `|rho x-rho y| <= 2* mdist x y).
Local Notation f x := (aer_phi 4 r ((rho x)^+2)).
Local Notation w := (fun x => a* f x).

(** Source for [aer_failure_radial_slope]: blueprint ce:failed,
    eq:ce:limitsign. It suffices to control the chord distance
    on a fourfold enlargement in the parameters. *)
Lemma aer_failure_radial_slope x y :
    rho x < r -> `|f x-f y|* r <= 16* mdist x y.
Proof.
move=> hx.
have own := lower x.
have near : mdist z x <= 4* r by move: rp; lra.
case: (leP (mdist z y) (4* r))=> [hy|hy].
- have raw := aer_failure_depth_lipschitz rp (nn x) (nn y).
  have cap := ler_wpM2l (ler0n R 8) (@upper x y near hy).
  by rewrite mulrA -natrM in cap; exact (le_trans raw cap).
have tri := metric_triangle z x y.
have /andP[xn x1] := aer_phi_bounds 4 r (sqr_ge0 (rho x)).
have /andP[yn y1] := aer_phi_bounds 4 r (sqr_ge0 (rho y)).
have le : `|f x-f y| <= 1 by rewrite ler_norml; apply/andP; split; lra.
have step := ler_piMl (ltW rp) le.
by move: rp; lra.
Qed.

(** Source for [aer_failure_radial_weight]: blueprint
    eq:ce:limitsign. A single multiplier works throughout
    the fixed interval of relative radii. *)
Theorem aer_failure_radial_weight : aer_inward_signed_weight z s w.
Proof.
have apos := (andP ap).1.
have off x (hx : r <= rho x) : f x = 0.
  exact (@aer_phi_outside R 4 r _ isT rp (lerXn2r 2 (ltW rp) (nn x) hx)).
constructor.
- move=> x.
  have /andP[lo hi] := aer_phi_bounds 4 r (sqr_ge0 (rho x)).
  by rewrite (mulr_ge0 (ltW apos) lo) (le_trans (ler_piMl lo (andP ap).2) hi).
- move=> x y; rewrite -mulrBr normrM (gtr0_norm apos).
  have le : `|f x-f y|* r <= 16* mdist x y.
    case: (ltP (rho x) r)=> xx; first exact (@aer_failure_radial_slope x y xx).
    case: (ltP (rho y) r)=> yy.
    - by rewrite distrC metric_sym; exact (@aer_failure_radial_slope y x yy).
    by rewrite (@off x xx) (@off y yy) subrr normr0 mul0r mulr_ge0 ?ler0n ?mdist_ge0.
  have cap := ler_wpM2r (mulr_ge0 (ltW apos) (ltW sp)) le.
  have step := ler_wpM2l (mdist_ge0 x y) price.
  rewrite -(ler_pM2r rp).
  apply: le_trans _ step.
  have E1 : a* `|f x-f y|* s* r = `|f x-f y|* r*(a* s) by ring.
  have E2 : mdist x y*(16* a* s) = 16* mdist x y*(a* s) by ring.
  by rewrite E1 E2.
move=> x hx.
have low := lower x.
have rx : r <= rho x by move: wide; lra.
by rewrite (@off x rx) mulr0.
Qed.
End FailureRadialWeight.
