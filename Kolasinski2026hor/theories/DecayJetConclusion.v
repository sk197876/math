(** Kolasiński, Lemma 10.5, equations (jet-bounded) and (jet-rate).
    Combine the dyadic bound and convergence of the actual
    comparison jets with their adjacent-scale estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP ContinuousMultilinearSealed RegularityStatement
  CoveringFamilyUP MetricClosedBalls RealPower ExtendedRealBounds.
From MK2 Require Import DecayJetActualLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetConclusion.
Variables (R : realType) (m l q : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R l).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation U s := ([set x : T | NX (x-0) < 32*s]).
Local Notation B s := (@metric_open_ball R T (0%R:T) (32*s)).
Local Notation K s := (@metric_closed_ball R T (0%R:T) (s/2)).
Local Notation Z j := (@ContinuousMultilinear.space R j X Y NX NY GX GY).
Local Notation ZN j := (@ContinuousMultilinear.norm R j X Y NX NY GX GY).
Variables (v : R -> X -> Y) (zeta : R -> R) (r r1 alpha C G M : R).
Local Notation D s j := (@regularity_jet R m Y _ JP (U s) (v (32*s)) j).
Local Notation d s j := (@regularity_jet R m Y _ JP (B s) (v (32*s)) j).
Local Notation exponent j := (1+alpha-j%:R).
Local Notation factor := ((2:R)^+10).
Local Notation bound := (extended_real_sup [set y : \bar R | exists s j x, 0 < s < r1 /\
  (j <= q)%N /\ K s x /\ y=(ZN j (D s j x))%:E]).

Local Lemma ball_norm_ball s : B s=U s.
Proof. by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE. Qed.

Theorem mk2_10_5_finish_comparison_jets :
  0 < r1 -> factor*r1 <= r -> 1 <= G -> 0 <= C ->
  (forall rho, 0 < rho < r -> 0 <= zeta rho <= C*real_power rho alpha) ->
  (forall s t j, 0 < s < r1 -> s <= t <= 2*s -> (j <= q)%N -> forall x, K s x ->
    ZN j (D s j x-D t j x) <= G*real_power s (1-j%:R)*zeta (factor*s)) ->
  (forall s j, r1/4 <= s < r1 -> (j <= q)%N -> forall x, K s x -> ZN j (D s j x) <= M) ->
  exists Gamma, 1 <= Gamma /\
    (forall s t j, 0 < s < r1 -> s <= t <= 2*s -> (j <= q)%N -> forall x, K s x ->
      ZN j (D s j x-D t j x) <= Gamma*real_power s (1-j%:R)*zeta (factor*s)) /\
    (q%:R <= alpha ->
      (bound < +oo)%E /\
      exists L : forall j, Z j,
        forall j, (j <= q)%N ->
          (forall s, 0 < s < r1 -> ZN j (D s j 0-L j) <= Gamma*real_power s (exponent j)) /\
          forall e, 0 < e -> exists delta, 0 < delta /\
            forall s, 0 < s < delta -> ZN j (D s j 0-L j) < e).
Proof.
move=> r10 cap G1 C0 decay adjacent anchor.
pose H := 2*(G*C*real_power factor alpha).
pose Gamma := Num.max G H.
have G0 := le_trans ler01 G1.
have Ge : G <= Gamma by rewrite /Gamma le_max lexx.
have He : H <= Gamma by rewrite /Gamma le_max lexx orbT.
exists Gamma; split; first exact (le_trans G1 Ge).
split.
- move=> s t j sr st jq x near.
  have s0 := (andP sr).1.
  have rescaled : 0 < factor*s < r.
    apply/andP; split; first by rewrite mulr_gt0 ?exprn_gt0 ?ltr0n.
    have bound_s : factor*s < factor*r1 by rewrite ltr_pM2l ?exprn_gt0 ?ltr0n ?(andP sr).2.
    exact: (lt_le_trans bound_s cap).
  apply: le_trans (adjacent s t j sr st jq x near) _.
  exact: (@ler_wpM2r R _ (andP (decay _ rescaled)).1 _ _
    (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _ Ge)).
move=> q_le.
have near s t j : 0 < s < r1 -> 0 < t < r1 -> s <= t <= 2*s -> (j <= q)%N ->
    forall x, K s x -> ZN j (d s j x-d t j x) <= G*real_power s (1-j%:R)*zeta (factor*s).
  rewrite !ball_norm_ball.
  by move=> sr _ st jq; exact: adjacent s t j sr st jq.
have outer s j : r1/4 <= s < r1 -> (j <= q)%N ->
    forall x, K s x -> ZN j (d s j x) <= M.
  by rewrite !ball_norm_ball; exact: anchor s j.
have [uniform [L limits]] := @mk2_10_5_actual_jet_limits R m l q (fun s => v (32*s)) zeta
  r r1 alpha C G M r10 cap q_le G0 C0 (fun rho range => (andP (decay rho range)).2) near outer.
have eq_jet s j : d s j = D s j by rewrite ball_norm_ball.
split.
- apply: (lt_le_trans uniform (lexx _)) || idtac.
  have heads : [set y : \bar R | exists s j x, 0 < s < r1 /\
      (j <= q)%N /\ K s x /\ y=(ZN j (d s j x))%:E] =
    [set y : \bar R | exists s j x, 0 < s < r1 /\
      (j <= q)%N /\ K s x /\ y=(ZN j (D s j x))%:E].
    by apply/seteqP; split=> y [s [j [x [sr [jq [Kx ->]]]]]]; exists s,j,x; rewrite eq_jet.
  by rewrite heads in uniform.
exists L=> j jq.
have [rate convergence] := limits j jq.
split.
- move=> s sr.
  rewrite -eq_jet.
  exact: (le_trans (rate s sr) (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _ He)).
by move=> e e0; have [delta [delta0 small]] := convergence e e0;
  exists delta; split=> // s sr; rewrite -eq_jet; exact: small s sr.
Qed.

End DecayJetConclusion.
