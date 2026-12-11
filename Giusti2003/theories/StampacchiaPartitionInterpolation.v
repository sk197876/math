(** Giusti (2003), Theorem 2.14, p. 67.
    Feed the strong partition bound and the BMO endpoint into the
    first Marcinkiewicz theorem. The bound is uniform in the partition
    when the two endpoint constants are uniform. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasurableFunctionUP CountablyMeasurableUP RealMetricBackground
  PartialFunctionBasic SummableRealFunctionUP RealPower.
From Giusti2003 Require Import MarcinkiewiczLevelSplit.
From Giusti2003 Require Import MarcinkiewiczOperatorBounds StampacchiaStrongEndpoint.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Interpolation.
Variables (R : realType) (X Y : choiceType) (V : lmodType R).
Variable N : V -> R.
Hypothesis hN : is_real_norm N.
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Hypotheses (hMu : is_measure mu) (hNu : is_measure nu).
Hypotheses (hMuCount : measure_countably_measurable mu setT)
  (hNuCount : measure_countably_measurable nu setT).
Variable op : (X -> V) -> Y -> R^o.
Local Notation SizeV v := (fun x => (N (v x) : real_line_metric R)).
Local Notation SizeW v := (fun y => (`|op v y| : real_line_metric R)).
Local Notation IntV v p b := (is_measure_integral mu
  (real_total_integrand (fun x => real_power (N (v x)) p)) b%:E).
Local Notation IntW v p b := (is_measure_integral nu
  (real_total_integrand (fun y => real_power `|op v y| p)) b%:E).
Local Notation W := R^o.
Local Notation NW := (fun x : W => `|x|).
Variable s : R.
Hypothesis hs : 1 < s.
Variables As Ainf : R.
Hypotheses (hAs : 0 <= As) (hAinf : 0 < Ainf).
Hypothesis hStrong : forall v b, IntV v s b ->
  exists l : R, IntW v s l /\ l <= real_power As s * b.
Hypothesis hBMO : forall v M, 0 <= M -> (forall x, N (v x) <= M) ->
  measure_almost_everywhere nu [set y | `|op v y| <= Ainf*M].

Theorem giusti_2_14_interpolate_partition (u : X -> V) (q b : R) :
  s < q ->
  is_measure_measurable_function mu (partial_function_total (SizeV u)) ->
  is_measure_measurable_function nu (partial_function_total (SizeW u)) ->
  (forall a : R, 0 < a -> measure_almost_everywhere nu
    [set y | `|op u y| <= `|op (giusti_marcinkiewicz_upper N u a) y| +
                  `|op (giusti_marcinkiewicz_lower N u a) y|]) ->
  IntV u q b ->
  exists c : R, 0 <= c /\ IntW u q c /\
    real_power c q^-1 <= real_power (q/(q-s)) q^-1 * 2 *
      real_power As (s/q) * real_power Ainf ((q-s)/q) * real_power b q^-1.
Proof.
move=> hsq hU hO hQuasi hu.
have hWeak : @giusti_marcinkiewicz_weak_endpoint R X Y V W N NW mu nu op s As.
  move=> v t c ht hC.
  have [l [hL hBound]] := @hStrong v c hC.
  exact: (@giusti_2_14_strong_to_weak R Y nu hNu (fun y => `|op v y|)
    s t c l As (lt_trans ltr01 hs) ht hL hBound).
have hQ a : 0 < a -> measure_almost_everywhere nu
    [set y | `|op u y| <= 1 * (`|op (giusti_marcinkiewicz_upper N u a) y| +
                  `|op (giusti_marcinkiewicz_lower N u a) y|)].
  move=> ha.
  apply: (measure_almost_everywhere_mono hNu _ (@hQuasi a ha))=> x hx.
  by rewrite /= mul1r.
have [c [hc [hI hBound]]] := @giusti_2_12_marcinkiewicz_on_truncations R X Y V W N NW
  hN (scalar_absolute_value_norm R) mu nu hMu hNu hMuCount hNuCount op 1 ltr01
  u hU hO hQ q s As Ainf b hs hsq hAs hAinf hWeak hBMO hu.
exists c; split=> //; split=> //.
by rewrite mulr1 in hBound.
Qed.
End Interpolation.
