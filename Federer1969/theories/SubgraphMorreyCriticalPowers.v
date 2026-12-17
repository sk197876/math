(** Federer (1969), 4.5.15, p. 511. The finite height
    powers at the critical gradient exponent follow
    from the preceding sharp Sobolev estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealPower RealNormUP NormMetric
  MeasureUP MeasureBasic MeasureIntegralUP MeasurableFunctionUP
  SummableRealFunctionUP TotalScalarLpUP LinfinitySequenceEnvelope
  SubgraphMorreySobolevExponent SubgraphMorreyLpFromPower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_morrey_critical_height_powers]:
    Federer 4.5.15, pp. 510–511. For a prescribed finite
    height exponent q choose r=n+q and s=nr/(n+r).
    Apply the subcritical inequality at s and restrict
    the powers from n to s and from r to q on the
    finite carrier by 2.4.4(6), p. 82. *)
Theorem subgraph_morrey_critical_height_powers (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu) (K : set X)
    (V n : R) (f g : X -> R) :
  2 <= n -> measure_measurable mu K -> mu K=V%:E ->
  is_measure_measurable_function mu (total_scalar_function f) ->
  (forall x, ~ K x -> f x=0) -> (forall x, ~ K x -> g x=0) ->
  (forall x, 0 <= g x) -> total_scalar_lp mu n%:E g ->
  (forall (s d : R), 1 <= s -> s < n -> 0 <= d ->
    is_measure_integral mu (real_total_integrand (fun x => real_power (g x) s)) d%:E ->
    exists a : R, is_measure_integral mu
      (real_total_integrand (fun x => real_power `|f x| (n*s/(n-s)))) a%:E) ->
  forall q, 1 <= q -> total_scalar_lp mu q%:E f.
Proof.
move=> hn hK hV hf hFoff hGoff hg hLp hSob q hq.
pose r := n+q.
have hr : n<r by rewrite /r ltrDl; exact: lt_le_trans ltr01 hq.
have [hs [hsn [hsr e]]] := @subgraph_morrey_sobolev_exponent R n r hn hr.
pose s := n*r/(n+r).
have hS0 : 0<s := lt_trans ltr01 hs.
have [d [hd hD]] := @subgraph_morrey_supported_lower_power R X mu hm K V s n g
  hK hV hS0 (ltW hsn) hg hGoff hLp.
have [a hA] := hSob s d (ltW hs) hsn hd hD.
change (n*s/(n-s) = r) in e.
rewrite e in hA.
have hr1 : 1 <= r := le_trans (ltW hs) (ltW hsr).
have hKf : (mu K < +oo)%E by rewrite hV ltry.
have hAbsOff x : ~ K x -> `|f x|=0 by move=> hx; rewrite hFoff // normr0.
have hFLp := @subgraph_morrey_supported_lp_from_power R X mu hm r f K a
  hr1 hf hK hKf hFoff hA.
have hAbsLp := @total_scalar_lp_absolute R X mu hm r%:E f hFLp.
have hq0 : 0<q := lt_le_trans ltr01 hq.
have hqr : q<=r by rewrite /r lerDr; lra.
have [b [_ hB]] := @subgraph_morrey_supported_lower_power R X mu hm K V q r
  (fun x => `|f x|) hK hV hq0 hqr (fun x => normr_ge0 _) hAbsOff hAbsLp.
exact: (@subgraph_morrey_supported_lp_from_power R X mu hm q f K b hq hf hK hKf hFoff hB).
Qed.
