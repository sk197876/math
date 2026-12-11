(** Giusti (2003), Theorems 2.12 and 2.13, pp. 63–66.
    Apply the distribution estimates to the actual quasilinear operator
    and the strict upper and closed lower pieces of a vector-valued input. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP MeasureUP MeasureAlmostUP MeasureIntegralUP
  MeasureAlmostBasic MeasureIntegralComparison LatticeL1ApproximationLaws
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP CountablyMeasurableUP
  RealMetricBackground RealPower SummableRealFunctionUP ExtendedRealOrderTopology.
From Giusti2003 Require Import MarcinkiewiczLevelSplit MarcinkiewiczPieceFubini
  MarcinkiewiczPieceMoments MarcinkiewiczMomentEstimate MarcinkiewiczFiniteCuts
  MarcinkiewiczWeakEndpoints MarcinkiewiczThreshold MarcinkiewiczNormConstants.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section OperatorBounds.
Variables (R : realType) (X Y : choiceType) (V W : lmodType R).
Variables (NV : V -> R) (NW : W -> R).
Hypotheses (hNV : is_real_norm NV) (hNW : is_real_norm NW).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Hypotheses (hMu : is_measure mu) (hNu : is_measure nu).
Hypotheses (hMuCount : measure_countably_measurable mu setT)
  (hNuCount : measure_countably_measurable nu setT).
Variable op : (X -> V) -> Y -> W.
Variable Q : R.
Hypothesis hQ : 0 < Q.
Local Notation SizeV v := (fun x => (NV (v x) : real_line_metric R)).
Local Notation SizeW v := (fun y => (NW (op v y) : real_line_metric R)).
Local Notation IntV v p c := (is_measure_integral mu
  (real_total_integrand (fun x => real_power (NV (v x)) p)) c%:E).
Local Notation IntW v p c := (is_measure_integral nu
  (real_total_integrand (fun y => real_power (NW (op v y)) p)) c%:E).
Local Notation Level v t := (nu (giusti_marcinkiewicz_superlevel NW op v t)).
Local Notation U v g := (giusti_marcinkiewicz_piece_moment mu (SizeV v)
  (giusti_marcinkiewicz_strict_cut g)).
Local Notation L v g := (giusti_marcinkiewicz_piece_moment mu (SizeV v)
  (giusti_marcinkiewicz_closed_cut g)).
Local Notation hV0 := (fun v => real_seminorm_nonnegative hNV.1 v).
Local Notation hW0 := (fun w => real_seminorm_nonnegative hNW.1 w).

Definition giusti_marcinkiewicz_weak_endpoint (s A : R) :=
  forall (v : X -> V) t b, 0 < t -> IntV v s b ->
    (Level v t <= (real_power A s / real_power t s)%:E * b%:E)%E.

Section OnTruncations.
Variable u : X -> V.
Hypotheses (hU : is_measure_measurable_function mu (partial_function_total (SizeV u)))
  (hO : is_measure_measurable_function nu (partial_function_total (SizeW u))).
Hypothesis hQuasi : forall a : R, 0 < a -> measure_almost_everywhere nu
  [set y | NW (op u y) <= Q *
    (NW (op (giusti_marcinkiewicz_upper NV u a) y) +
     NW (op (giusti_marcinkiewicz_lower NV u a) y))].

Lemma giusti_2_12_weak_upper_piece (p s A gamma t b : R) :
  1 < s -> s < p -> 0 <= A -> 0 < gamma -> 0 < t ->
  giusti_marcinkiewicz_weak_endpoint s A -> IntV u p b ->
  (Level (giusti_marcinkiewicz_upper NV u (gamma*t)) (t/(2*Q)) <=
    (real_power (2*Q*A) s * real_power t (-s))%:E * U u gamma s t)%E.
Proof.
move=> hs hsp hA hg ht hWeak hi.
have hT : 0 < t/(2*Q) by rewrite divr_gt0 ?mulr_gt0 ?ltr0n.
have [c [hMoment _]] := @giusti_2_12_finite_upper_piece R X mu hMu (SizeV u) hU
  (fun x => hV0 (u x)) t gamma p s b ht hg hsp hi.
have hc := @giusti_2_12_strict_cut_is_upper_piece R X V NV hNV mu hMu u hU
  t gamma s c (lt_trans ltr01 hs) hMoment.
rewrite hMoment -giusti_marcinkiewicz_weak_coefficient //.
exact: (hWeak (giusti_marcinkiewicz_upper NV u (gamma*t)) _ _ hT hc).
Qed.

Lemma giusti_2_13_weak_lower_piece (p r A gamma t b : R) :
  1 < p -> p < r -> 0 <= A -> 0 < t ->
  giusti_marcinkiewicz_weak_endpoint r A -> IntV u p b ->
  (Level (giusti_marcinkiewicz_lower NV u (gamma*t)) (t/(2*Q)) <=
    (real_power (2*Q*A) r * real_power t (-r))%:E * L u gamma r t)%E.
Proof.
move=> hp hpr hA ht hWeak hi.
have hp0 := lt_trans ltr01 hp.
have hT : 0 < t/(2*Q) by rewrite divr_gt0 ?mulr_gt0 ?ltr0n.
have [c [hMoment _]] := @giusti_2_13_finite_lower_piece R X mu hMu (SizeV u) hU
  (fun x => hV0 (u x)) t gamma p r b hp0 hpr hi.
have hc := @giusti_2_13_closed_cut_is_lower_piece R X V NV hNV mu hMu u hU
  t gamma r c (lt_trans hp0 hpr) hMoment.
rewrite hMoment -giusti_marcinkiewicz_weak_coefficient //.
exact: (hWeak (giusti_marcinkiewicz_lower NV u (gamma*t)) _ _ hT hc).
Qed.

Theorem giusti_2_12_operator_moment_bound_on_truncations (p s As Ainf b : R) :
  1 < s -> s < p -> 0 <= As -> 0 < Ainf ->
  giusti_marcinkiewicz_weak_endpoint s As ->
  (forall v M, 0 <= M -> (forall x, NV (v x) <= M) ->
    measure_almost_everywhere nu [set y | NW (op v y) <= Ainf*M]) ->
  IntV u p b ->
  let gamma := (2*Q*Ainf)^-1 in
  exists c : R, 0 <= c /\
    c <= p*real_power (2*Q*As) s*((p-s)^-1 / real_power gamma (p-s))*b /\ IntW u p c.
Proof.
move=> hs hsp hAs hAinf hWeak hStrong hi gamma.
have h2Q : 0 < 2*Q by rewrite mulr_gt0 ?ltr0n.
have hg : 0 < gamma by rewrite /gamma invr_gt0 mulr_gt0.
apply: (@giusti_2_12_moment_estimate R X Y mu nu hMu hNu
  (SizeV u) (SizeW u) hU hO (fun x => hV0 (u x)) (fun y => hW0 (op u y))
  hMuCount hNuCount gamma hg p s (real_power (2*Q*As) s) b hs hsp hi)=> t ht.
have e : gamma*t = t/(2*Q*Ainf) by rewrite /gamma mulrC.
have hScale : 0 < t/(2*Q*Ainf) by rewrite -e mulr_gt0.
have hQsplit := @hQuasi (t/(2*Q*Ainf)) hScale.
have h := @giusti_2_12_bounded_piece_removed R X Y V W NV NW hNV nu hNu op Q hQ
  u t Ainf ht hAinf hStrong hQsplit.
rewrite -e in h.
exact: (le_trans h (giusti_2_12_weak_upper_piece hs hsp hAs hg ht hWeak hi)).
Qed.

Theorem giusti_2_13_operator_moment_bound_on_truncations (p s r As Ar b gamma : R) :
  1 < s -> s < p -> p < r -> 0 <= As -> 0 <= Ar -> 0 < gamma ->
  giusti_marcinkiewicz_weak_endpoint s As -> giusti_marcinkiewicz_weak_endpoint r Ar ->
  IntV u p b ->
  exists c : R, 0 <= c /\
    c <= p*(real_power (2*Q*As) s*((p-s)^-1 / real_power gamma (p-s)) +
            real_power (2*Q*Ar) r*((r-p)^-1 / real_power gamma (p-r)))*b /\ IntW u p c.
Proof.
move=> hs hsp hpr hAs hAr hg hWeakS hWeakR hi.
have hp := lt_trans hs hsp.
apply: (@giusti_2_13_moment_estimate R X Y mu nu hMu hNu
  (SizeV u) (SizeW u) hU hO (fun x => hV0 (u x)) (fun y => hW0 (op u y))
  hMuCount hNuCount gamma hg p s r _ _ b hs hsp hpr
  (real_power_nonnegative _ _) (real_power_nonnegative _ _) hi)=> t ht.
pose f := giusti_marcinkiewicz_upper NV u (gamma*t).
pose g := giusti_marcinkiewicz_lower NV u (gamma*t).
have hSplit := @hQuasi (gamma*t) (mulr_gt0 hg ht).
have e : (fun x => f x + g x) = u by exact: giusti_marcinkiewicz_split.
have hFG : measure_almost_everywhere nu
    [set y | NW (op (fun x => f x + g x) y) <= Q*(NW (op f y)+NW (op g y))].
  by rewrite e.
have h := @giusti_2_12_superlevel_split R X Y V W NW nu hNu op Q hQ f g t hFG.
rewrite e in h.
apply: le_trans h _.
rewrite /f /g.
apply: leeD.
- exact: (giusti_2_12_weak_upper_piece hs hsp hAs hg ht hWeakS hi).
exact: (@giusti_2_13_weak_lower_piece p r Ar gamma t b hp hpr hAr ht hWeakR hi).
Qed.
Lemma giusti_marcinkiewicz_input_integral_nonnegative (p b : R) :
  IntV u p b -> 0 <= b.
Proof.
move=> hi; rewrite -lee_fin.
apply: (measure_integral_monotone hMu (@real_total_zero_integral R X mu hMu) hi).
apply: (measure_almost_everywhere_mono hMu _ (measure_almost_everywhere_true hMu))=> x _.
exists 0%E, (real_power (NV (u x)) p)%:E; split; first exact/real_total_integrand_graph.
split; first exact/real_total_integrand_graph.
rewrite lee_fin; exact: real_power_nonnegative.
Qed.

Theorem giusti_2_12_marcinkiewicz_on_truncations (p s As Ainf b : R) :
  1 < s -> s < p -> 0 <= As -> 0 < Ainf ->
  giusti_marcinkiewicz_weak_endpoint s As ->
  (forall v M, 0 <= M -> (forall x, NV (v x) <= M) ->
    measure_almost_everywhere nu [set y | NW (op v y) <= Ainf*M]) ->
  IntV u p b ->
  exists c : R, 0 <= c /\ IntW u p c /\
    real_power c p^-1 <=
      real_power (p/(p-s)) p^-1 * (2*Q) *
      real_power As (s/p) * real_power Ainf ((p-s)/p) * real_power b p^-1.
Proof.
move=> hs hsp hAs hAinf hWeak hStrong hi.
have [c [hc [hB hI]]] :=
  giusti_2_12_operator_moment_bound_on_truncations hs hsp hAs hAinf hWeak hStrong hi.
exists c; split=> //; split=> //.
have hp : 0 < p := lt_trans (lt_trans ltr01 hs) hsp.
have hDiff : 0 < p-s by rewrite subr_gt0.
have hC : 0 <= p*real_power (2*Q*As) s*
    ((p-s)^-1 / real_power (2*Q*Ainf)^-1 (p-s)).
  have hD : 0 <= (p-s)^-1 by rewrite invr_ge0 ltW.
  exact: (mulr_ge0 (mulr_ge0 (ltW hp) (real_power_nonnegative _ _))
    (divr_ge0 hD (real_power_nonnegative _ _))).
have h := @giusti_marcinkiewicz_root_bound R p c _ b hp hc hC
  (giusti_marcinkiewicz_input_integral_nonnegative hi) hB.
by rewrite (@giusti_2_12_norm_constant R s p Q As Ainf hs hsp hQ hAs hAinf) in h.
Qed.

Theorem giusti_2_13_marcinkiewicz_on_truncations (p s r As Ar b : R) :
  1 < s -> s < p -> p < r -> 0 < As -> 0 < Ar ->
  giusti_marcinkiewicz_weak_endpoint s As -> giusti_marcinkiewicz_weak_endpoint r Ar ->
  IntV u p b ->
  let theta := giusti_2_13_left_exponent s p r in
  let eta := giusti_2_13_right_exponent s p r in
  exists c : R, 0 <= c /\ IntW u p c /\
    real_power c p^-1 <=
      real_power (p*((p-s)^-1 + (r-p)^-1)) p^-1 * (2*Q) *
      real_power As theta * real_power Ar eta * real_power b p^-1.
Proof.
move=> hs hsp hpr hAs hAr hWeakS hWeakR hi theta eta.
have hp : 0 < p := lt_trans (lt_trans ltr01 hs) hsp.
have hQ2 : 0 < 2*Q by rewrite mulr_gt0 ?ltr0n.
pose Ks := real_power (2*Q*As) s.
pose Kr := real_power (2*Q*Ar) r.
have hKs : 0 < Ks := real_power_strictly_positive s (mulr_gt0 hQ2 hAs).
have hKr : 0 < Kr := real_power_strictly_positive r (mulr_gt0 hQ2 hAr).
pose gamma := giusti_2_13_threshold s r Ks Kr.
have hg : 0 < gamma by exact: giusti_2_13_threshold_positive hKs hKr.
have [c [hc [hC hI]]] :=
  @giusti_2_13_operator_moment_bound_on_truncations p s r As Ar b gamma hs hsp hpr
    (ltW hAs) (ltW hAr) hg hWeakS hWeakR hi.
exists c; split=> //; split=> //.
have e := @giusti_2_13_balanced_constant R s p r Ks Kr hsp hpr hKs hKr.
change (is_true (c <= p*(Ks*((p-s)^-1 / real_power gamma (p-s)) +
                Kr*((r-p)^-1 / real_power gamma (p-r)))*b)) in hC.
rewrite e in hC.
have hB : 0 <= p*((p-s)^-1 + (r-p)^-1) *
  (real_power Ks ((r-p)/(r-s)) * real_power Kr ((p-s)/(r-s))).
  have hSp : 0 <= (p-s)^-1 by rewrite invr_ge0 subr_ge0 ltW.
  have hPr : 0 <= (r-p)^-1 by rewrite invr_ge0 subr_ge0 ltW.
  exact: (mulr_ge0 (mulr_ge0 (ltW hp) (addr_ge0 hSp hPr))
    (mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _))).
have h := @giusti_marcinkiewicz_root_bound R p c _ b hp hc hB
  (giusti_marcinkiewicz_input_integral_nonnegative hi) hC.
by rewrite /Ks /Kr (@giusti_2_13_norm_constant R s p r Q As Ar hs hsp hpr hQ
  (ltW hAs) (ltW hAr)) in h.
Qed.
End OnTruncations.

Hypothesis hQuasi : forall (f g : X -> V), measure_almost_everywhere nu
  [set y | NW (op (fun x => f x+g x) y) <= Q*(NW (op f y)+NW (op g y))].
Variable u : X -> V.
Hypotheses (hU : is_measure_measurable_function mu (partial_function_total (SizeV u)))
  (hO : is_measure_measurable_function nu (partial_function_total (SizeW u))).

Lemma giusti_marcinkiewicz_quasilinear_truncations a :
  0 < a -> measure_almost_everywhere nu
  [set y | NW (op u y) <= Q *
    (NW (op (giusti_marcinkiewicz_upper NV u a) y) +
     NW (op (giusti_marcinkiewicz_lower NV u a) y))].
Proof.
move=> _.
have h := hQuasi (giusti_marcinkiewicz_upper NV u a) (giusti_marcinkiewicz_lower NV u a).
by rewrite giusti_marcinkiewicz_split in h.
Qed.

Definition giusti_2_12_operator_moment_bound :=
  @giusti_2_12_operator_moment_bound_on_truncations u hU hO giusti_marcinkiewicz_quasilinear_truncations.
Definition giusti_2_13_operator_moment_bound :=
  @giusti_2_13_operator_moment_bound_on_truncations u hU hO giusti_marcinkiewicz_quasilinear_truncations.
Definition giusti_2_12_marcinkiewicz :=
  @giusti_2_12_marcinkiewicz_on_truncations u hU hO giusti_marcinkiewicz_quasilinear_truncations.
Definition giusti_2_13_marcinkiewicz :=
  @giusti_2_13_marcinkiewicz_on_truncations u hU hO giusti_marcinkiewicz_quasilinear_truncations.
End OperatorBounds.
