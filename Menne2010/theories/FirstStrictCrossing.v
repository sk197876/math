(** Menne (2010), 3.5, p. 380. The first radius at which
    the strict reverse comparison can occur is the infimum
    of the set of strict reverse comparisons. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FirstStrictCrossing.
Variable R : realType.
Variables a b : R.
Variables f g : R -> R.
Local Notation segment := [set x | a <= x <= b].

Theorem menne_3_5 :
  a < b ->
  (forall x y, segment x -> segment y -> x <= y -> f x <= f y) ->
  (forall x, segment x -> forall epsilon, 0 < epsilon ->
    exists d, 0 < d /\ forall y, segment y -> y < x -> x-y < d ->
      `|f y-f x| < epsilon) ->
  (forall x, segment x -> forall epsilon, 0 < epsilon ->
    exists d, 0 < d /\ forall y, segment y -> `|y-x| < d ->
      `|g y-g x| < epsilon) ->
  g a <= f a -> f b < g b ->
  exists xi, a <= xi < b /\ f xi = g xi /\
    forall t, segment t -> t <= xi -> g t <= f t.
Proof.
move=> ab increasing left_continuous continuous_g initial final.
have a_segment : segment a by rewrite /segment /= lexx ltW.
have b_segment : segment b by rewrite /segment /= lexx andbT ltW.
have point_from_left x d : a < x -> x <= b -> 0 < d ->
    exists y, segment y /\ y < x /\ x-y < d.
  move=> ax xb dp.
  pose step := Num.min (x-a) d / 2.
  have step_positive : 0 < step.
    by apply: divr_gt0 _ (ltr0n R 2); rewrite lt_min subr_gt0 ax dp.
  have ax_step : step <= x-a.
    have smaller : Num.min (x-a) d <= x-a by rewrite ge_min lexx.
    rewrite /step ler_pdivrMr ?ltr0n //; lra.
  have step_small : step < d.
    have smaller : Num.min (x-a) d <= d by rewrite ge_min lexx orbT.
    rewrite /step ltr_pdivrMr ?ltr0n //; lra.
  exists (x-step); split.
  - apply/andP; split; lra.
  - split; lra.
pose bad := [set x | segment x /\ f x < g x].
have nonempty_bad : nonempty bad by exists b; split.
have lower_a : lbound bad a.
  by move=> x [inside _]; exact: (andP inside).1.
have bounded_bad : has_lbound bad by exists a.
have inf_exists : has_inf bad by split.
pose xi := inf bad.
have a_xi : a <= xi := lb_le_inf nonempty_bad lower_a.
have no_bad_before t : segment t -> t < xi -> g t <= f t.
  move=> inside before; rewrite leNgt; apply/negP=> reverse.
  have contradiction := lt_le_trans before (ge_inf bounded_bad (conj inside reverse)).
  by move: contradiction; rewrite ltxx.
have xi_b : xi < b.
  pose e := (g b-f b)/2.
  have ep : 0 < e by rewrite /e divr_gt0 ?subr_gt0 ?ltr0n.
  have [d [dp near_b]] := continuous_g b b_segment e ep.
  have [t [inside [before close]]] := point_from_left b d ab (lexx b) dp.
  have tg := near_b t inside.
  have tg_bound : `|g t-g b| < e.
    apply: tg; by rewrite (distrC t b) ger0_norm ?subr_ge0 ?ltW.
  have tf := increasing t b inside b_segment (ltW before).
  have t_bad : bad t.
    split=> //.
    move: tg_bound; rewrite ltr_norml=> /andP [lower _].
    rewrite /e in lower; lra.
  exact (le_lt_trans (ge_inf bounded_bad t_bad) before).
have xi_segment : segment xi by rewrite /segment /= a_xi ltW.
have lower_value : g xi <= f xi.
  have [at_a|different] := eqVneq xi a; first by rewrite at_a.
  have ax : a < xi by rewrite lt_neqAle eq_sym different a_xi.
  rewrite leNgt; apply/negP=> reverse.
  pose e := (g xi-f xi)/3.
  have ep : 0 < e by rewrite /e divr_gt0 ?subr_gt0 ?ltr0n.
  have [df [dfp near_f]] := left_continuous xi xi_segment e ep.
  have [dg [dgp near_g]] := continuous_g xi xi_segment e ep.
  have dp : 0 < Num.min df dg by rewrite lt_min dfp dgp.
  have [t [inside [before close]]] := point_from_left xi (Num.min df dg) ax (ltW xi_b) dp.
  move: close; rewrite lt_min=> /andP [cf cg].
  have f_near := near_f t inside before cf.
  rewrite ltr_norml in f_near.
  have /andP [_ upper] := f_near.
  have t_near : `|t-xi| < dg by rewrite distrC ger0_norm ?subr_ge0 ?ltW.
  have g_near := near_g t inside t_near.
  rewrite ltr_norml in g_near.
  have /andP [lower _] := g_near.
  have earlier := no_bad_before t inside before.
  rewrite /e in upper lower; lra.
have upper_value : f xi <= g xi.
  rewrite leNgt; apply/negP=> reverse.
  pose e := (f xi-g xi)/2.
  have ep : 0 < e by rewrite /e divr_gt0 ?subr_gt0 ?ltr0n.
  have [d [dp near_g]] := continuous_g xi xi_segment e ep.
  have [t [inside bad_t] near] := inf_adherent dp inf_exists.
  have xi_t : xi <= t := ge_inf bounded_bad (conj inside bad_t).
  have close : `|t-xi| < d by rewrite ger0_norm ?subr_ge0 // ltrBlDr addrC.
  have g_near := near_g t inside close.
  rewrite ltr_norml in g_near.
  have /andP [_ upper] := g_near.
  have lower := increasing xi t xi_segment inside xi_t.
  rewrite /e in upper; lra.
exists xi; split; first by rewrite a_xi xi_b.
split; first by apply/eqP; rewrite eq_le upper_value lower_value.
move=> t inside before.
have [strict|equal] := ltP t xi; first exact: no_bad_before t inside strict.
have -> : t = xi by apply/eqP; rewrite eq_le before equal.
exact: lower_value.
Qed.

End FirstStrictCrossing.
