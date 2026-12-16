(** OpenAI (2026), Lemma 7.1. Passage to a common scale for all tests. *)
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

Section FitInitialMassUniform.
Variable R : realType.

(** Source for [aer_fit_initial_tail]: blueprint eq:ce:typical.
    Express convergence along dilations in terms of small
    positive physical radii. *)
Lemma aer_fit_initial_tail (f : R -> R) (L e : R) :
  f @ +oo --> (L : R^o) -> 0 < e -> exists r, 0 < r /\
  forall s : R, 0 < s <= r -> `|f (s^-1)-L| <= e.
Proof.
move=> cv ep.
have [t [_ ok]] := (@cvgrPdistC_lt R R^o _ _ _ f L).1 cv e ep.
pose M := `|t|+1.
have high : t < M by apply: le_lt_trans (ler_norm _) _; rewrite ltrDl.
have mp : 0 < M by rewrite /M; apply: lt_le_trans ltr01 _; rewrite lerDr normr_ge0.
exists M^-1; split; first by rewrite invr_gt0.
move=> s /andP[sp small]; apply: ltW; apply: ok.
apply: (lt_le_trans high).
by rewrite -[leLHS]invrK lef_pV2 ?posrE ?invr_gt0.
Qed.

(** Source for [aer_fit_initial_common]: blueprint ce:fit.
    Only finitely many tests need a common radius. *)
Lemma aer_fit_initial_common (J : finType) (P : J -> R -> Prop) (t : R) :
  0 < t -> (forall j, exists r, 0 < r /\ forall s, 0 < s <= r -> P j s) ->
  exists r, 0 < r <= t /\ forall s, 0 < s <= r -> forall j, P j s.
Proof.
move=> tp choose.
have reduce (A : seq J) : exists r, 0 < r <= t /\
    forall s, 0 < s <= r -> forall j, j \in A -> P j s.
  elim: A=> [|i A [r [/andP[rp rt] test]]].
  - exists t; by rewrite tp lexx.
  have [v [vp fresh]] := choose i.
  exists (Num.min r v); split; first by rewrite lt_min ge_min rp vp rt.
  move=> s; rewrite le_min=> /andP[sp /andP[sr sv]] j.
  rewrite in_cons=> /orP[/eqP ->|old].
  - exact (fresh s (introT andP (conj sp sv))).
  exact (test s (introT andP (conj sp sr)) j old).
have [r [rr test]] := reduce (enum J).
exists r; split=> // s ok j.
by apply: (test s ok j); rewrite mem_enum.
Qed.

(** Source for [aer_fit_initial_triangle]: blueprint ce:fit.
    Compare one test and its approximant at two radii. *)
Lemma aer_fit_initial_triangle (M f g f0 g0 a b : R) :
  0 < M -> `|f-g| <= M/4 -> `|f0-g0| <= M/4 ->
  `|g-b| <= M/8 -> `|g0-b| <= M/8 -> `|f0-a| <= M/8 -> `|f-a| <= M.
Proof.
rewrite !ler_norml.
move=> mp /andP[l1 h1] /andP[l2 h2] /andP[l3 h3] /andP[l4 h4] /andP[l5 h5].
by apply/andP; split; lra.
Qed.
End FitInitialMassUniform.
