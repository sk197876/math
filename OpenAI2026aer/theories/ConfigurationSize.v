(** OpenAI (2026), Proposition 8.4, blueprint in:finish.
    The second moment controls each entry of the local configuration. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealPower RealPowerDivision RealPowerNaturalHausdorff
  RealPowerContinuity MeasureUP MeasureBasic MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic MeasureAlmostUP MeasureAlmostBasic MeasureRestriction
  RealTotalCharacteristicBounds CardinalProductCounterexample.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConfigurationSize.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Hypothesis mm : is_measure mu.
Variable z : X -> R.
Local Notation int f b := (is_measure_integral mu (real_total_integrand f) b%:E).

(** Source for [aer_small_height_on_majority]: blueprint in:finish,
    paragraph preceding eq:in:highermoment. Every subset of mass
    at least v times the reference volume contains a point of
    controlled height. The subset need not be measurable. *)
Lemma aer_small_height_on_majority (A : set X) (v M H V B : R) :
  0 < v -> 0 <= M -> 0 < H -> 0 < V ->
  int (fun x => (z x)^+2) B -> B <= M*H*V ->
  ((v*V)%:E <= mu A)%E ->
  exists x, A x /\ z x <= Num.sqrt ((1+M)/v)*Num.sqrt H.
Proof.
move=> vp m0 hp volume ib upper mass.
pose c := (1+M)/v*H.
have num : 0 < 1+M by rewrite ltr_wpDr.
have cp : 0 < c by rewrite /c mulr_gt0 ?divr_gt0.
pose F := [set x | c < (z x)^+2].
have mf : measure_measurable mu F :=
  @real_total_positive_level_measurable R X mu mm _ c ib.1.
apply: contrapT=> bad.
have sub : A `<=` F.
  move=> x ax.
  have hi : Num.sqrt ((1+M)/v)*Num.sqrt H < z x.
    by rewrite ltNge; apply/negP=> low; apply: bad; exists x.
  have p := mulr_ge0 (sqrtr_ge0 ((1+M)/v)) (sqrtr_ge0 H).
  have sq : (Num.sqrt ((1+M)/v)*Num.sqrt H)^+2 < (z x)^+2 by rewrite (ltrXn2r 2 p hi).
  by rewrite exprMn !sqr_sqrtr ?divr_ge0 ?ltW // in sq.
have lower := @real_total_integral_level_lower_bound R X mu mm F _ _ c mf cp ib
  (fun x => sqr_ge0 (z x)) (fun x fx => ltW fx).
have cp' : (0 <= c%:E)%E by rewrite lee_fin ltW.
have step := le_trans (lee_wpmul2l cp' (le_trans mass (measure_mono mm sub))) lower.
rewrite -EFinM lee_fin in step.
have eqn : c*(v*V) = (1+M)*H*V by rewrite /c; field; rewrite (gt_eqF vp).
rewrite eqn mulrDl mul1r mulrDl in step.
have strict : M*H*V < H*V+M*H*V by rewrite ltrDr mulr_gt0.
by move: (lt_le_trans strict (le_trans step upper)); rewrite ltxx.
Qed.

(** Source for [aer_configuration_entry]: blueprint in:finish,
    paragraph preceding eq:in:highermoment. Each entry is matched
    on a set of fixed relative mass. Use the same height bound for
    every entry, including repeated entries. *)
Lemma aer_configuration_entry (v M H V B K a : R) :
  0 < v -> 0 <= M -> 0 < H -> 0 < V ->
  int (fun x => (z x)^+2) B -> B <= M*H*V ->
  ((v*V)%:E <= mu [set x | (a <= z x + K*Num.sqrt H)%R])%E ->
  a <= (Num.sqrt ((1+M)/v)+K)*Num.sqrt H.
Proof.
move=> vp m0 hp volume ib upper mass.
have [x [low high]] := aer_small_height_on_majority vp m0 hp volume ib upper mass.
by rewrite mulrDl; exact (le_trans low (lerD high (lexx _))).
Qed.

(** Source for [aer_configuration_height]: blueprint in:finish,
    eq:in:highermoment. The distance function need only bound the
    distance to some entry. A closest entry suffices. *)
Lemma aer_configuration_height (v M H V B K : R) (d : X -> R) (x : X) :
  0 < v -> 0 <= M -> 0 < H -> 0 < V ->
  int (fun y => (z y)^+2) B -> B <= M*H*V ->
  (exists a, z x <= a+d x /\
    ((v*V)%:E <= mu [set y | (a <= z y + K*Num.sqrt H)%R])%E) ->
  z x <= (Num.sqrt ((1+M)/v)+K)*Num.sqrt H + d x.
Proof.
move=> vp m0 hp volume ib upper [a [near mass]].
exact (le_trans near (lerD (aer_configuration_entry vp m0 hp volume ib upper mass) (lexx _))).
Qed.
End ConfigurationSize.
