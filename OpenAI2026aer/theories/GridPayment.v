(** OpenAI (2026), Lemma 6.4. Charge all bands at once. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal
  topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP
  CoveringFamilyLaws EuclideanMetricSeparability MeasureUP MeasureBasic
  MeasureIntegralUP MeasureIntegralComparison PartialExtendedOrderLoci
  MeasureAlmostUP MeasureAlmostBasic SummableRealFunctionUP SummableRealArithmetic
  StieltjesDistributionFunction RealTotalCharacteristicBounds TopologicalBorel
  CharacteristicFunctionUP CharacteristicFunctionSealed MeasureCharacteristicIntegral
  RealMetricBackground MetricProductBackground MetricSubsetBackground
  InnerNormedTopology RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian ContactHeatKernel ContactRoom
  ContactBorelSource ContactTransfer ContactMeasure ChargeKernel ChargeRadius
  ChargeTests ChargePeriodic ChargePeriodised ContactWeight.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridPayment.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation U := (@metric_open_ball R X).
Local Notation measure := (set X -> \bar R).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation l := (16*1:R).
Local Notation A := (@aer_charge_radius R m 2 1).
Local Notation z0 := (@aer_contact_midpoint R m l).
Local Notation cube := (@aer_contact_cube R m l).
Local Notation K := (@aer_contact_gaussian R m l).
Local Notation F := (@aer_contact_average R m K).
Local Notation finite := (@aer_contact_finite_measure R X).

(** Source for [aer_grid_charge]: blueprint eq:pk:all-contact-bound.
    The upper test on the derivative scale has factor c.
    The threshold test and its double have the same bound. *)
Definition aer_grid_charge (c : R) :=
  2* E (9/2)*(4* A)^+m* c.

(** Source for [aer_grid_charge_positive]: blueprint
    eq:pk:threshold-payment. *)
Lemma aer_grid_charge_positive (c : R) :
    0 < c -> 0 < aer_grid_charge c.
Proof.
move=> cp.
have ap := lt_le_trans (ltr0n R 2)
  (@aer_charge_radius_bound R m 2 1 (ltr0n R 2) ltr01).1.
exact (mulr_gt0 (mulr_gt0 (mulr_gt0 (ltr0n R 2) (real_exponential_positive laws _))
  (exprn_gt0 m (mulr_gt0 (ltr0n R 4) ap))) cp).
Qed.

Variables (h nu : measure) (Z D : set X) (c theta rho : R).
(** Source for [aer_grid_charge_test]: blueprint eq:pk:threshold-payment. *)
Definition aer_grid_charge_test (x : X) (u v : R) :=
  [ /\ 0 < u <= v, v <= rho, B x (A* v) `<=` D,
       theta <= F nu (x,v) &
       F nu (x,2* v) <= theta /\ F h (x,u) <= c* theta ].

(** Source for [aer_grid_payment]: blueprint pk:completion
    following eq:pk:bottom-remainder. Choose one derivative
    radius and one threshold radius for each centre.
    Neither choice need be measurable. *)
Theorem aer_grid_payment :
    (0 < m)%N -> finite h -> finite nu -> nu (~` cube) = 0%E ->
    0 < c -> 0 < theta -> A* rho <= 1 ->
    (forall x, Z x -> mdist z0 x <= 1) ->
    (forall x, Z x -> exists u v, aer_grid_charge_test x u v) ->
    (h Z <= (aer_grid_charge c)%:E * nu D)%E.
Proof.
move=> mp fh fn null cp tp short mid hit.
have select x : exists p : (R * R)%type, Z x -> aer_grid_charge_test x p.1 p.2.
  case: (pselect (Z x))=> zx; last by exists (0,0).
  by have [u [v law]] := hit _ zx; exists (u,v).
have [p choose] := choice select.
have ap := lt_le_trans (ltr0n R 2)
  (@aer_charge_radius_bound R m 2 1 (ltr0n R 2) ltr01).1.
have price : aer_grid_charge c = 2* E (9/2)*(4* A)^+m/theta*(c* theta).
  have cancel (t : R) : t/theta*(c*theta) = t*c.
    by rewrite [c*theta]mulrC mulrA divfK // gt_eqF.
  by rewrite cancel.
rewrite price.
apply: (@aer_charge_periodised R m h nu Z D (fun x => (p x).2)
  (fun x => (p x).1) 1 theta (c* theta) rho l mp (mulr_gt0 (ltr0n R 16) ltr01)
  fh fn null ltr01 tp (ltW (mulr_gt0 cp tp))).
- by move=> x zx; have [uv cap _ _ _] := choose _ zx.
- move=> x zx y hy; have [_ _ sub _ _] := choose _ zx.
  exact (sub y (ltW hy)).
- move=> x zx; have [_ cap _ _ _] := choose _ zx.
  have l8 : 8*1 < l by lra.
  apply: (@aer_contact_room_subset R m l z0 x (4*1) _
    (@aer_contact_midpoint_room R m l 1 l8)).
  by have := le_trans (ler_wpM2l (ltW ap) cap) short; have := mid x zx; lra.
by move=> x zx; have [_ _ _ lo [up pay]] := choose _ zx; rewrite mul1r.
Qed.
End GridPayment.
