(** Allard (1972), proof of 6.1, p. 456, display (13). If V is a varifold
    in an open set W with Radon first variation, B(y, R) ⊆ W and
    R ||δV|| B(y, r) ≤ ξ ||V|| B(y, r) for 0 < r < R, then blueprint lemma
    new:mono with Λ = ξ / R gives that Θ^k(||V||, y) is a real number c and
      r^{-k} ||V|| B(y, r) ≤ s^{-k} ||V|| B(y, s) exp ξ,
      α(k) c ≤ s^{-k} ||V|| B(y, s) exp ξ
    for 0 < r ≤ s ≤ R. The weights of these balls are finite, and the
    statement uses their real values. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra.
From Federer Require Import EuclideanInnerProduct InnerMetric MetricClosedBalls
  MetricSubsetBackground EuclideanBallVolume EuclideanClosedBallCompact MetricDensities
  PartialFunctionUP RealExponentialUP RealExponentialSealed RealExponentialLaws MeasureUP
  MeasureBasic MeasurePushforward.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardMonotonicityLemmaStatement AllardSplittingLocal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardSplittingDensity.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Ball := (@metric_closed_ball R X).
Local Notation exp := (@RealExponential.exponential R).
Local Notation alpha := (euclidean_unit_ball_volume R k).
Local Notation laws := (@RealExponential.laws R).

(** Source for [allard_6_1_density]: the first paragraph of the proof of
    Allard 6.1, p. 456, display (13), from blueprint lemma new:mono with
    Λ = ξ / R. Supporting result. *)
Theorem allard_6_1_density (hmono : allard_new_mono_statement R n k) (W : set X)
    (V : set (@metric_subset R GB (pi @^-1` W)) -> \bar R) (y : X) (xi Rad : R) :
  let weight := varifold_weight (@allard_local_to_ambient R n k W V) in
  let variation := @allard_local_total_first_variation R n k W V in
  (1 <= k)%N -> open W -> @allard_local_varifold R n k W V ->
  (forall C : set X, compact C -> C `<=` W -> (variation C < +oo)%E) ->
  0 < Rad -> Ball y Rad `<=` W -> 0 <= xi ->
  (forall r, 0 < r -> r < Rad -> (Rad%:E * variation (Ball y r) <= xi%:E * weight (Ball y r))%E) ->
  let w r := fine (weight (Ball y r)) in
  [/\ forall r, 0 < r -> r <= Rad -> weight (Ball y r) = (w r)%:E,
    exists c : R, partial_function_graph (metric_density k weight) y c%:E /\
      forall s, 0 < s -> s <= Rad -> alpha * c <= (s ^+ k)^-1 * w s * exp xi &
    forall r s, 0 < r -> r <= s -> s <= Rad -> (r ^+ k)^-1 * w r <= (s ^+ k)^-1 * w s * exp xi].
Proof.
move=> weight variation k1 open_W is_V radon_V Rad0 ball_W xi0 hyp w.
have W_y : W y by apply: ball_W; rewrite /metric_closed_ball /= mdistxx ltW.
pose Lambda := xi / Rad.
have Lambda0 : 0 <= Lambda by rewrite divr_ge0 // ltW.
have hyp' r : 0 < r -> r < Rad -> (variation (Ball y r) <= Lambda%:E * weight (Ball y r))%E.
  move=> r0 rR.
  have := lee_wpmul2l (_ : (0 <= (Rad^-1)%:E)%E) (hyp r r0 rR).
  rewrite !muleA -!EFinM mulVf ?gt_eqF // mul1e mulrC; apply.
  by rewrite lee_fin invr_ge0 ltW.
have [mono [c [density bounds]]] := hmono W V y Rad Lambda k1 open_W is_V radon_V W_y Rad0
  ball_W Lambda0 hyp'.
have weight_measure : is_measure weight.
  apply: measure_pushforward_is_measure; apply: measure_pushforward_is_measure.
  by have [] := is_V.
have finite r : 0 < r -> r <= Rad -> weight (Ball y r) = (w r)%:E.
  move=> r0 rR; rewrite /w fineK // ge0_fin_numE; last exact: measure_nonnegative.
  apply: allard_local_weight_finite=> //.
    exact: euclidean_closed_metric_ball_compact.
  by move=> x hx; apply: ball_W; exact: le_trans hx rR.
have w0 r : 0 <= w r by rewrite /w fine_ge0 // measure_nonnegative.
have exp_ge1 r : 0 <= r -> 1 <= exp (Lambda * r).
  move=> r0; rewrite -(real_exponential_zero laws) real_exponential_order.
  exact: mulr_ge0.
have exp_le r : r <= Rad -> exp (Lambda * r) <= exp xi.
  move=> rR; rewrite real_exponential_order.
  apply: le_trans (ler_wpM2l Lambda0 rR) _.
  by rewrite /Lambda divfK // gt_eqF.
have lower r : 0 < r -> (r ^+ k)^-1 * w r <= (r ^+ k)^-1 * w r * exp (Lambda * r).
  move=> r0; rewrite -[X in X <= _]mulr1; apply: ler_wpM2l; last exact: exp_ge1 (ltW r0).
  by apply: mulr_ge0; [rewrite invr_ge0 exprn_ge0 // ltW | exact: w0].
have upper s : 0 < s -> s <= Rad -> (s ^+ k)^-1 * w s * exp (Lambda * s) <=
    (s ^+ k)^-1 * w s * exp xi.
  move=> s0 sR; apply: ler_wpM2l; last exact: exp_le.
  by apply: mulr_ge0; [rewrite invr_ge0 exprn_ge0 // ltW | exact: w0].
split=> //.
- exists c; split=> // s s0 sR.
  apply: le_trans (upper s s0 sR); exact: (bounds s s0 sR).1.
- move=> r s r0 rs sR; apply: le_trans (lower r r0) _.
  apply: le_trans _ (upper s (lt_le_trans r0 rs) sR).
  move: sR; rewrite le_eqVlt=> /orP [/eqP sE|sR]; last exact: mono.
  by rewrite sE in rs *; exact: (bounds r r0 rs).2.
Qed.

End AllardSplittingDensity.
