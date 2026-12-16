(** OpenAI (2026), Lemma 5.3. Gaussian comparison for the error. *)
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
  InwardTent InwardSignedWeight ContactOscillation SignedBell.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SignedBellTail.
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

Local Notation err := (2^+m* E (-((b/s)^+2/4))).
Hypotheses (sp : 0 < s) (sb : s <= b).

(** Source for [aer_signed_bell_tail]: blueprint eq:ex:threshold-cells.
    The minimum of the two exponential values is bounded
    by their geometric mean. Retain the Gaussian at twice
    the scale in the resulting estimate. *)
Lemma aer_signed_bell_tail y :
    0 <= f y-Num.max 0 (f y-cut) <=
      E (-((b/s)^+2/4))* bell (mdist x y/(2* s)).
Proof.
have fp := ltW (real_exponential_positive laws (-((mdist x y/s)^+2/2))).
have cp := ltW (real_exponential_positive laws (-((b/s)^+2/2))).
have eqn : (mdist x y/(2* s))^+2/2 = (mdist x y/s)^+2/8.
  by field; rewrite gt_eqF.
have xx := sqr_ge0 (mdist x y/s).
rewrite eqn -(real_exponential_add laws).
case: (leP 0 (f y-cut))=> diff.
- have le : cut <= f y by lra.
  rewrite real_exponential_order in le.
  rewrite opprB [f y+_]addrCA subrr addr0.
  by rewrite cp /= real_exponential_order; lra.
have le : f y <= cut by lra.
rewrite real_exponential_order in le.
by rewrite subr0 fp /= real_exponential_order; lra.
Qed.

(** Source for [aer_signed_bell_split]: blueprint eq:ex:threshold-cells.
    Multiplication by the initial cut-off leaves the
    inner part unchanged. *)
Theorem aer_signed_bell_split (u : X -> R) :
    (forall y, 0 <= u y <= 1) ->
    (forall y, mdist x y <= b -> u y = 1) ->
    exists v : X -> R, @aer_inward_signed_weight R X x b v /\
      forall y, 0 <= u y* G y - A* H* v y <= err*(u y* G2 y).
Proof.
move=> values on.
have [hp test] := @aer_signed_bell_test R X x s b sp sb.
exists (fun y => w y); split=> // y.
have same : u y* w y = w y.
  case: (leP (mdist x y) b)=> near; first by rewrite on // mul1r.
  by rewrite (aer_inward_signed_zero test (ltW near)) mulr0.
have up := (andP (values y)).1.
have ap := ltW (aer_gaussian_prefactor_positive m sp).
have eqn : u y* G y - A* H* w y = u y* A*(f y-Num.max 0 (f y-cut)).
  have paid : H* w y = Num.max 0 (f y-cut).
    by rewrite mulrC divfK // (gt_eqF hp).
  rewrite -{1}same /aer_gaussian -{2}paid.
  by ring.
have [lo hi] := andP (aer_signed_bell_tail y).
rewrite eqn; apply/andP; split; first exact (mulr_ge0 (mulr_ge0 up ap) lo).
apply: (le_trans (ler_wpM2l (mulr_ge0 up ap) hi)).
rewrite /aer_gaussian [(2* s)^+m]exprMn le_eqVlt; apply/orP; left; apply/eqP.
by field; rewrite ?(gt_eqF (exprn_gt0 m sp)) ?(gt_eqF (exprn_gt0 m (ltr0n R 2))).
Qed.
End SignedBellTail.
