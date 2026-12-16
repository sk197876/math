(** OpenAI (2026), Lemma 7.1. Uniform approximation of the rescaled tests. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import MetricClosedBalls FiniteSeparatedMetricNetUP
  RealMetricBackground.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FitInitialMassNet.
Variables (R : realType) (X : metricType R).
Variable K : set X.
Local Notation line := (real_line_metric R).

(** Source for [aer_fit_initial_test]: blueprint ce:fit.
    Translate the tests before approximating them. Only
    their common bound, Lipschitz constant and support enter. *)
Definition aer_fit_initial_test (f : X -> R) :=
  [ /\ forall x, `|f x| <= 1,
    forall x y, `|f x-f y| <= mdist x y &
    forall x, ~ K x -> f x = 0 ].

(** Source for [aer_fit_initial_rounding]: blueprint ce:fit.
    Compare each value first with the value at a nearby
    sample point and then with its rounded value. *)
Lemma aer_fit_initial_rounding (d a b c e t : R) :
  `|a-b| <= d -> `|c-e| <= d -> `|t-a| <= d -> `|t-c| <= d -> `|b-e| <= 4*d.
Proof.
rewrite !ler_norml.
move=> /andP[a1 a2] /andP[b1 b2] /andP[c1 c2] /andP[d1 d2].
by apply/andP; split; lra.
Qed.

(** Source for [aer_fit_initial_net]: blueprint ce:fit,
    eq:ce:typical. Choose one test for each list of rounded
    values on a finite net of the common support. *)
Theorem aer_fit_initial_net (x0 : X) (d : R) :
  compact K -> 0 < d ->
  exists (J : finType) (g : J -> X -> R),
    (forall j, aer_fit_initial_test (g j)) /\
    forall f, aer_fit_initial_test f -> exists j, forall x, `|f x-g j x| <= 4*d.
Proof.
move=> ck dp.
have [A na] := @compact_finite_separated_metric_net_exists R X x0 K d ck dp.
have [B nb] := @compact_finite_separated_metric_net_exists R
  [the metricType R of line] 0 `[-1,1] d (@segment_compact R (-1) 1) dp.
pose J := [the finType of {ffun A -> B}].
pose hit (j : J) (f : X -> R) := forall i : A, `|val (j i)-f (val i)| <= d.
have rounded (f : X -> R) (ok : aer_fit_initial_test f) : exists j, hit j f.
  have [small _ _] := ok.
  have choose (i : A) : exists b : B, `|val b-f (val i)| <= d.
    have hi : f (val i) \in `[-1,1].
      by move: (small (val i)); rewrite ler_norml /= in_itv.
    have [y by0 close] := finite_metric_net_covers nb hi.
    exists (@FSetSub _ B y by0).
    by move: close; rewrite /metric_closed_ball /= real_line_metric_distanceE.
  have [c ready] := choice choose.
  pose j : J := [ffun i => c i].
  exists j=> i; by rewrite /j ffunE.
have pick (j : J) : exists g, aer_fit_initial_test g /\
    ((exists f, aer_fit_initial_test f /\ hit j f) -> hit j g).
  case: (pselect (exists f, aer_fit_initial_test f /\ hit j f))=> [[f [ok meet]]|none].
  - by exists f.
  exists (fun _ => 0); split; last by move=> v; case: (none v).
  split=> //.
  - by move=> x; rewrite normr0 ler01.
  by move=> x y; rewrite subrr normr0 mdist_ge0.
have [g selected] := choice pick.
exists J,g; split; first by move=> j; exact (selected j).1.
move=> f ok; have [j meet] := rounded f ok.
have match0 := (selected j).2 (ex_intro _ f (conj ok meet)).
have [_ lf off] := ok; have [_ lg offg] := (selected j).1.
exists j=> x; case: (pselect (K x))=> kx; last first.
  by rewrite (off x kx) (offg x kx) subrr normr0 mulr_ge0 ?ler0n ?ltW.
have [y ay close] := finite_metric_net_covers na kx.
pose i := @FSetSub _ A y ay.
have ny : mdist y x <= d := close.
have h1 := le_trans (lf y x) ny; have h2 := le_trans (lg y x) ny.
have h3 : `|val (j i)-f y| <= d := meet i.
have h4 : `|val (j i)-g j y| <= d := match0 i.
exact (aer_fit_initial_rounding h1 h2 h3 h4).
Qed.
End FitInitialMassNet.
