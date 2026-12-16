(** OpenAI (2026), Lemma 6.3. The mass of the full terminal cubes. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions cardinality reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralComparison PartialFunctionUP PartialExtendedOrderLoci
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  FlatExponentialPowerBound RealPower
  CoveringFamilyUP MetricClosedBalls FiniteCoverMeasureBounds
  TopologicalBorel BorelFamilyBasic BorelFunctionUP BorelFunctionBasic.
From OpenAI2026aer Require Import IntegralCauchy PackingForest PackingDensities PackingTerminal FluxControlled FluxMarked FluxPacking.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GridAction.
Variable R : realType.

Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Variables (X : metricType R) (J : countType) (T : finType).
Variables (Q : T -> J -> set X) (d : T -> J -> R) (mu : set X -> \bar R).
Variables (L B S : R) (k n : nat).
Local Notation marked t := (@aer_flux_marked X J (Q t) R setT (d t) mu
  L (E (-(2* B))) (E (-B)) k).
Local Notation controlled t := (@aer_flux_controlled X J (Q t) R setT (d t) mu).
Local Notation cb := (@metric_closed_ball R X).
Local Notation final t := (@aer_packing_terminal X J (Q t) R (marked t) (d t) S n).

(** Source for [aer_grid_terminal]: blueprint eq:pk:packed-witnesses.
    Retain the full cubes of every terminal generation
    and take their union over the finite family of grids. *)
Definition aer_grid_terminal :=
  \bigcup_(t in setT) \bigcup_(i in final t) Q t i.

(** Source for [aer_grid_terminal_borel]: blueprint pk:completion. *)
Lemma aer_grid_terminal_borel :
    (forall t i, borel_set (Q t i)) -> borel_set aer_grid_terminal.
Proof.
move=> b.
apply: borel_set_countable_union; first exact: countableP.
move=> t _; apply: borel_set_countable_union; first exact: countableP.
by move=> i _; exact (b t i).
Qed.

(** Source for [aer_grid_action]: blueprint eq:pk:packed-witnesses.
    Apply Lemma 6.3 in each grid. The contact centres
    need no measurable assignment to the grids. *)
Theorem aer_grid_action (depth : J -> nat) (vol : set X -> \bar R)
    (r s : R) (N : nat) :
    is_measure mu -> (mu setT < +oo)%E ->
    (forall t, aer_packing_forest (Q t) depth) ->
    (forall t, aer_packing_densities (Q t) setT (d t) mu vol) ->
    1 < L -> 0 < r -> 0 < s ->
    L^+(k+8)* s <= S -> L^+2* E (-B) < E (-(2* B))/L^+8* r^+N ->
    (mu aer_grid_terminal <=
      (#|T|%:R*((1-(L^+10)^-1)^+n+N%:R*(r/s)))%:E * mu setT)%E.
Proof.
move=> mm fm forest dens big rp sp gap cover.
pose c := (1-(L^+10)^-1)^+n+N%:R*(r/s).
pose region t := \bigcup_(i in final t) Q t i.
have finite : mu setT \is a fin_num by rewrite (ge0_fin_numE (measure_nonnegative mm setT)).
have cap t : (mu (region t) <= (c* fine (mu setT))%:E)%E.
  rewrite EFinM (fineK finite).
  exact (@aer_flux_packing X J (Q t) depth R setT (d t) mu vol L
    (E (-(2* B))) (E (-B)) k r S s n N (forest t) (dens t)
    (real_exponential_positive laws _) big rp sp gap cover).
have bound := @measure_finite_indexed_cover R X T mu mm aer_grid_terminal
  region (ltac:(by move=> y)).
have cmp : (\sum_t mu (region t) <= \sum_(t : T) (c* fine (mu setT))%:E)%E.
  by apply: lee_sum=> t _; exact (cap t).
rewrite sumEFin sumr_const -mulr_natl mulrA EFinM (fineK finite) in cmp.
exact (le_trans bound cmp).
Qed.
End GridAction.
