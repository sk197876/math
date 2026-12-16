(** OpenAI (2026), Lemma 6.2. Comparison with the volume of the cube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP
  RealMetricBackground InnerMetric InnerNorm GrassmannAbbreviations EuclideanInnerProduct Hom
  MetricClosedBalls CoveringFamilyUP.
From OpenAI2026aer Require Import IntegralCauchy FluxWindow GaussianKernel GaussianTail ExcessTailWeight ChargeKernel FluxWindowGaussian.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxWindowPeak.
Variable R : realType.

Local Notation pow := (@real_power R).
Local Notation E := (@RealExponential.exponential R).
Local Notation Lg := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Variable m : nat.
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation P := (pow (2* pi) (-(m%:R/2))).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Variables (x y : X) (s L : R).
Local Notation V := [the metricType R of X].
Local Notation G t := (@aer_gaussian R V x t m y).
Local Notation r := (mdist x y / s).
Local Notation M := (@aer_flux_window R L).
Local Notation C := ((5:R)*2^+m).

(** Source for [aer_flux_window_peak]: blueprint eq:pk:cube-range
    and eq:pk:flux-upper. The weighted Gaussian on the whole
    space is bounded using the side of the chosen cube. *)
Lemma aer_flux_window_peak (b : R) :
    0 < s -> 0 < b -> b <= 40*(M* s) ->
    C* P*(40* M)^+m <= L ->
    G s*(1+r^+2) <= L/b^+m.
Proof.
move=> sp bp upper budget.
have cp := mulr_gt0 (ltr0n R 5) (exprn_gt0 m (ltr0n R 2)).
have pp := @aer_charge_normalisation R m.
have sn := ltW sp.
have mn : 0 <= M := sqrtr_ge0 _.
have dbl := mulr_gt0 (ltr0n R 2) sp.
have hi := @aer_charge_peak R m x (2* s) y dbl.
apply: le_trans (@aer_flux_quadratic_dilation R m x y s sp) _.
apply: le_trans (ler_wpM2l (ltW cp) hi) _.
rewrite mulrA ler_pdivlMr ?exprn_gt0 //.
rewrite mulrAC ler_pdivrMr ?exprn_gt0 //.
rewrite [(2* s)^+m]exprMn.
have pos := mulr_ge0 (ltW cp) (ltW pp).
have bn := ltW bp.
have big := lerXn2r m bn (le_trans bn upper) upper.
apply: le_trans (ler_wpM2l pos big) _.
rewrite [40*(M* s)]mulrA exprMn mulrA.
have nn := mulr_ge0 pos (exprn_ge0 m (mulr_ge0 (ler0n R 40) mn)).
apply: le_trans (ler_wpM2r (exprn_ge0 m sn) budget) _.
apply: (ler_wpM2l (le_trans nn budget)).
have p2 := ler_weXn2l (ler1n R 2) (leq0n m).
rewrite expr0 in p2.
exact (ler_peMl (exprn_ge0 m sn) p2).
Qed.

(** Source for [aer_flux_window_normalise]: blueprint
    eq:pk:moment-dilation. The patch measure v is
    bounded below in physical units. The multiplier
    of the Gaussian is the reciprocal of the change
    of scale in m dimensions. *)
Lemma aer_flux_window_normalise (u v c A : R) (j : nat) :
    0 < s -> 0 < L -> 1 <= Lg L -> 0 <= A ->
    40* A^+2 <= j%:R -> mdist x y <= A* M* s ->
    0 < u -> 0 < c -> c* s^+m <= u* v -> 1 <= L* c* P ->
    1 <= L^+j.+1* v*(u* G s).
Proof.
move=> sp lp big an size close up cp volume cost.
have pp := @aer_charge_normalisation R m.
have powp := exprn_gt0 m sp.
have jp := exprn_gt0 j lp.
have product := le_trans (ltW (mulr_gt0 cp powp)) volume.
have bound := @aer_flux_window_floor R m x y s L A j sp lp big an size close.
rewrite mulrA [(L^+j.+1* v)* u]mulrAC -[L^+j.+1* u* v]mulrA.
apply: le_trans cost _.
have eqn : L* c* P = L^+j.+1*(c* s^+m)*(P/s^+m*(L^+j)^-1).
  by rewrite exprS; field; rewrite (gt_eqF powp) (gt_eqF jp).
rewrite eqn.
apply: ler_pM (mulr_ge0 (ltW (exprn_gt0 _ lp)) (ltW (mulr_gt0 cp powp))) _ _ bound.
- exact (ltW (mulr_gt0 (divr_gt0 pp powp) (ltac:(by rewrite invr_gt0) : 0 < (L^+j)^-1))).
exact (ler_wpM2l (ltW (exprn_gt0 _ lp)) volume).
Qed.
End FluxWindowPeak.
