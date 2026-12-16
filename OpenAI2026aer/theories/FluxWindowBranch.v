(** OpenAI (2026), Lemma 6.2. The three regions of the flux integral. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP
  RealMetricBackground InnerMetric InnerNorm GrassmannAbbreviations EuclideanInnerProduct Hom
  MetricClosedBalls CoveringFamilyUP CharacteristicFunctionUP CharacteristicFunctionSealed.
From OpenAI2026aer Require Import IntegralCauchy FluxWindow GaussianKernel GaussianTail ExcessTailWeight ChargeKernel FluxWindowGaussian FluxWindowPeak FluxWindowTest.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxWindowBranch.
Variable R : realType.

Local Notation pow := (@real_power R).
Local Notation E := (@RealExponential.exponential R).
Local Notation Lg := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Variable m : nat.
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation P := (pow (2* pi) (-(m%:R/2))).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Variables (x : X) (s L a : R).
Local Notation V := [the metricType R of X].
Local Notation G t := (@aer_gaussian R V x t m).
Local Notation M := (@aer_flux_window R L).
Local Notation C := ((5:R)*2^+m).
Local Notation cb := (@metric_closed_ball R V).
Variable Z : choiceType.
Variables (y : Z -> X) (f e : Z -> R).
Local Notation r z := (mdist x (y z) / s).
Local Notation g t z := (a*(f z* G t (y z))).
Local Notation tilt z := (g s z*(1+(r z)^+2)* e z).
Local Notation tail z := (C/L^+10*(g (2* s) z* e z)).
Hypotheses (sp : 0 < s) (ap : 0 < a) (cf : forall z, 0 <= f z <= 1)
  (en : forall z, 0 <= e z).
Variables (b p : R) (H D : set Z) (Y W U F : Z -> R).
Local Notation chi := (@CharacteristicFunction.value R Z).
Local Notation law := (@CharacteristicFunction.laws R Z).
Local Notation q z := (L/b^+m*(a* chi H z)).
Local Notation w z := (a*(chi D z* e z)).

(** Source for [aer_flux_indicator]: blueprint eq:pk:bad-volume. *)
Local Lemma aer_flux_indicator (B : set Z) z : 0 <= chi B z.
Proof.
case: (pselect (B z))=> bz.
- by rewrite (characteristic_on_set (law B) bz) ler01.
by rewrite (characteristic_off_set (law B) bz).
Qed.

(** Source for [aer_flux_window_branch]: blueprint
    eq:pk:bad-flux and eq:pk:reverse-fraction. Use the
    moment estimate only on H. On D use the density
    of tilt. Elsewhere only the tail remains. *)
Lemma aer_flux_window_branch (z : Z) :
    1 <= L -> 1 <= Lg L -> 0 < b -> b <= 40*(M* s) ->
    C* P*(40* M)^+m <= L ->
    (f z != 0 -> cb x (M* s) (y z) -> H z \/ D z) ->
    (H z -> 0 <= Y z /\ g s z* pow (Y z) p <= W z) ->
    0 <= W z -> 0 <= U z -> U z <= g s z*(Y z)^+2 ->
    (F z)^+2 <= U z* tilt z ->
    [ /\ 0 <= U z, 0 <= tilt z, (F z)^+2 <= U z* tilt z,
      0 <= q z /\ 0 <= W z /\ 0 <= tail z /\ 0 <= w z &
      [ /\ 0 <= g s z, 0 <= Y z, g s z <= q z,
        g s z* pow (Y z) p <= W z & U z <= g s z*(Y z)^+2 ] \/
        tilt z <= tail z \/ tilt z <= (L^+3/b^+m)* w z ].
Proof.
move=> l1 logl bp reach price cases moment wn un bound sq.
have lp := lt_le_trans ltr01 l1.
have an := ltW ap.
have gn t (tp : 0 < t) : 0 <= g t z :=
  mulr_ge0 an (mulr_ge0 (andP (cf z)).1 (ltW (aer_gaussian_positive x m tp (y z)))).
have tn := mulr_ge0 (mulr_ge0 (gn s sp) (addr_ge0 ler01 (sqr_ge0 (r z)))) (en z).
have cn := mulr_ge0 (ler0n R 5) (exprn_ge0 m (ler0n R 2)).
have tailn := mulr_ge0 (divr_ge0 cn (exprn_ge0 10 (ltW lp)))
  (mulr_ge0 (gn _ (mulr_gt0 (ltr0n R 2) sp)) (en z)).
split=> //.
- split; first exact (mulr_ge0 (divr_ge0 (ltW lp) (exprn_ge0 m (ltW bp)))
    (mulr_ge0 an (aer_flux_indicator H z))).
  by split=> //; split=> //; exact (mulr_ge0 an (mulr_ge0 (aer_flux_indicator D z) (en z))).
case: (eqVneq (f z) 0)=> [fz|nz].
- right; left; apply: le_trans _ tailn; by rewrite fz mul0r mulr0 !mul0r.
case: (leP (mdist x (y z)) (M* s))=> dist.
- have [low high] := @aer_flux_tilt_peak R m x (y z) s L a (f z) (e z)
    sp ap (cf z) (en z) b l1 bp reach price.
  case: (cases nz dist)=> [hz|dz].
  + left; have [pn wp] := moment hz.
    split=> //; first exact (gn s sp).
    by rewrite (characteristic_on_set (law H) hz) mulr1.
  right; right; by rewrite (characteristic_on_set (law D) dz) mul1r.
right; left.
exact (@aer_flux_tilt_far R m x (y z) s L a (f z) (e z) sp ap
  (cf z) (en z) lp logl (ltW dist)).
Qed.
End FluxWindowBranch.
