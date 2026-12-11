(** Giusti (2003), Theorem 2.14, (2.50)–(2.51), pp. 67–68.
    Use the two weak endpoints of the centered operator in
    Marcinkiewicz II and compute the powers of the input constants. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealNormUP MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasurableFunctionUP CountablyMeasurableUP RealMetricBackground
  PartialFunctionBasic SummableRealFunctionUP RealPower.
From Giusti2003 Require Import MarcinkiewiczLevelSplit MarcinkiewiczNormConstants.
From Giusti2003 Require Import MarcinkiewiczOperatorBounds StampacchiaConstants.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FinalInterpolation.
Variables (R : realType) (X Y : choiceType) (V W : lmodType R).
Variables (NV : V -> R) (NW : W -> R).
Hypotheses (hNV : is_real_norm NV) (hNW : is_real_norm NW).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Hypotheses (hMu : is_measure mu) (hNu : is_measure nu).
Hypotheses (hMuCount : measure_countably_measurable mu setT)
  (hNuCount : measure_countably_measurable nu setT).
Variable op : (X -> V) -> Y -> W.
Local Notation SizeV v := (fun x => (NV (v x) : real_line_metric R)).
Local Notation SizeW v := (fun y => (NW (op v y) : real_line_metric R)).
Local Notation IntV v p b := (is_measure_integral mu
  (real_total_integrand (fun x => real_power (NV (v x)) p)) b%:E).
Local Notation IntW v p b := (is_measure_integral nu
  (real_total_integrand (fun y => real_power (NW (op v y)) p)) b%:E).
Local Notation Weak := (@giusti_marcinkiewicz_weak_endpoint R X Y V W NV NW mu nu op).

Definition giusti_2_14_final_coefficient (s p q B : R) :=
  real_power (p*((p-s)^-1 + (q-p)^-1)) p^-1 * 2 *
  real_power 2 (giusti_2_13_left_exponent s p q) *
  real_power B (giusti_2_13_right_exponent s p q).

Theorem giusti_2_14_interpolate_centered (u : X -> V) (s p q As Ainf B b : R) :
  1 < s -> s < p -> p < q -> 0 < As -> 0 < Ainf -> 0 < B ->
  is_measure_measurable_function mu (partial_function_total (SizeV u)) ->
  is_measure_measurable_function nu (partial_function_total (SizeW u)) ->
  (forall a : R, 0 < a -> measure_almost_everywhere nu
    [set y | NW (op u y) <= NW (op (giusti_marcinkiewicz_upper NV u a) y) +
                    NW (op (giusti_marcinkiewicz_lower NV u a) y)]) ->
  Weak s (2*As) -> Weak q (B * real_power As (s/q) * real_power Ainf ((q-s)/q)) ->
  IntV u p b ->
  exists c : R, 0 <= c /\ IntW u p c /\
    real_power c p^-1 <= giusti_2_14_final_coefficient s p q B *
      real_power As (s/p) * real_power Ainf ((p-s)/p) * real_power b p^-1.
Proof.
move=> hs hsp hpq hAs hAi hB hU hO hQuasi hWeakS hWeakQ hu.
pose Aq := B * real_power As (s/q) * real_power Ainf ((q-s)/q).
have hAq : 0 < Aq.
  rewrite /Aq !mulr_gt0 //.
  - exact: real_power_strictly_positive.
  exact: real_power_strictly_positive.
have hSA : 0 < 2*As by rewrite mulr_gt0 ?ltr0n.
have hQ a : 0 < a -> measure_almost_everywhere nu
    [set y | NW (op u y) <= 1 * (NW (op (giusti_marcinkiewicz_upper NV u a) y) +
                    NW (op (giusti_marcinkiewicz_lower NV u a) y))].
  move=> ha.
  apply: (measure_almost_everywhere_mono hNu _ (@hQuasi a ha))=> x hx.
  by rewrite /= mul1r.
have [c [hc [hI hBound]]] := @giusti_2_13_marcinkiewicz_on_truncations R X Y V W NV NW
  hNV hNW mu nu hMu hNu hMuCount hNuCount op 1 ltr01 u hU hO hQ
  p s q (2*As) Aq b hs hsp hpq hSA hAq hWeakS hWeakQ hu.
exists c; split=> //; split=> //.
pose theta := giusti_2_13_left_exponent s p q.
pose eta := giusti_2_13_right_exponent s p q.
pose C := real_power (p*((p-s)^-1 + (q-p)^-1)) p^-1.
rewrite mulr1 in hBound.
rewrite (@real_power_product R 2 As theta (@ler0n R 2) (ltW hAs)) in hBound.
have he := @giusti_2_14_endpoint_constants R s p q As Ainf B hs hsp hpq hAs hAi (ltW hB).
have hRewrite : C * 2 * (real_power 2 theta * real_power As theta) * real_power Aq eta =
    C * 2 * real_power 2 theta * (real_power As theta * real_power Aq eta) by ring.
rewrite hRewrite he in hBound.
rewrite /giusti_2_14_final_coefficient -/C -/theta -/eta.
by move: hBound; rewrite -!mulrA.
Qed.
End FinalInterpolation.
