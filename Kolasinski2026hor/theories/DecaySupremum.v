(** MK2, proof of Theorem 9.25. The small-scale estimate for
    each comparison graph passes to the supremum over radii,
    and the bound coming from its height and the cylinder mass
    gives a uniform bound for that supremum. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals lra.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecaySupremum.
Variable R : realType.
Variables beta xi : R -> R.
Local Notation image t := (beta @` [set rho : R | 0 < rho <= t]).
Definition mk2_9_25_decay_supremum t := sup (image t).
Local Notation zeta := mk2_9_25_decay_supremum.
Local Notation scale j := ((2:R)^+j).

Lemma mk2_9_25_decay_supremum_specification t B :
  0 < t -> (forall rho, 0 < rho <= t -> beta rho <= B) ->
  (forall rho, 0 < rho <= t -> beta rho <= zeta t) /\
  (forall b, (forall rho, 0 < rho <= t -> beta rho <= b) -> zeta t <= b).
Proof.
move=> t0 bound.
have nonempty : image t !=set0.
  have in_interval : [set rho : R | 0 < rho <= t] t.
    by change (is_true (0 < t <= t)); rewrite t0 lexx.
  by exists (beta t), t.
have has_top : has_sup (image t).
  split; first exact: nonempty.
  by exists B=> z [rho interval <-]; exact: bound.
split.
- move=> rho interval; apply: (sup_upper_bound has_top); by exists rho.
- move=> b bound_b; apply: ge_sup; first exact: nonempty.
  by move=> z [rho interval <-]; exact: bound_b.
Qed.

Theorem mk2_9_25_decay_supremum_at_radius r0 B C kappa :
  0 < r0 -> 0 < C -> 0 < kappa ->
  (forall rho, 0 < rho -> scale 8*rho < r0 -> beta rho <= B) ->
  (forall t, 0 < t -> scale 8*t < r0 -> xi t <= C*zeta t) ->
  (forall rho, 0 < rho -> scale 18*rho < r0 -> beta rho <= C^-1*kappa*xi (scale 10*rho)) ->
  exists r, r = Num.min 1 (r0/scale 20) /\ 0 < r <= 1 /\
    (exists b, forall s, 0 < s < r -> zeta s <= b) /\
    forall s, 0 < scale 20*s < r -> zeta s <= kappa*zeta (scale 20*s).
Proof.
move=> r0_pos C0 k0 beta_bound xi_zeta beta_xi.
have scale_pos j : 0 < scale j by rewrite exprn_gt0 ?ltr0n.
have scale_mono i j : (i <= j)%N -> scale i <= scale j.
  by move=> ij; apply: ler_weXn2l; rewrite ?ler1n.
pose r := Num.min 1 (r0/scale 20).
have r_positive : 0 < r by rewrite /r lt_min ltr01 divr_gt0 ?scale_pos.
have r_one : r <= 1 by rewrite /r ge_min lexx.
have r_scaled : r <= r0/scale 20 by rewrite /r ge_min lexx orbT.
have r0_bound : r <= r0.
  rewrite /r ge_min; apply/orP; right.
  rewrite ler_pdivrMr ?scale_pos // -{1}(mulr1 r0) ler_pM2l //.
  exact: scale_mono 0%N 20%N (leq0n _).
have r_small t : t < r -> scale 8*t < r0.
  move=> tr.
  have lt_scaled : scale 8*t < scale 8*r by rewrite ltr_pM2l ?scale_pos.
  apply: lt_le_trans lt_scaled _.
  apply: le_trans (@ler_wpM2r R _ (ltW r_positive) _ _ (scale_mono 8%N 20%N (erefl true))) _.
  by move: r_scaled; rewrite ler_pdivlMr ?scale_pos // mulrC.
have bounded t : 0 < t < r -> (forall rho, 0 < rho <= t -> beta rho <= B).
  by move=> /andP[t0 tr] rho /andP[rho0 rhot]; apply: beta_bound; [exact: rho0 | exact: r_small (le_lt_trans rhot tr)].
exists r; split; first reflexivity.
split; first by rewrite r_positive r_one.
split.
- exists B=> s range.
  have bound := bounded s range.
  exact: (@mk2_9_25_decay_supremum_specification s B (andP range).1 bound).2 B bound.
move=> s /andP[ss0 ssr].
have s0 : 0 < s by move: ss0; rewrite pmulr_rgt0 ?scale_pos.
have one_scale : 1 <= scale 20 := scale_mono 0%N 20%N (leq0n _).
have s_small : s < r := le_lt_trans (ltac:(by rewrite -{1}(mul1r s) ler_pM2r) : s <= scale 20*s) ssr.
have bounds_s := @mk2_9_25_decay_supremum_specification s B s0 (bounded s (andb_true_intro (conj s0 s_small))).
have bounds_large := @mk2_9_25_decay_supremum_specification (scale 20*s) B ss0
  (bounded _ (andb_true_intro (conj ss0 ssr))).
apply: bounds_s.2=> rho /andP[rho0 rhos].
have near : scale 18*rho <= scale 20*s.
  apply: le_trans (@ler_wpM2l R _ (ltW (scale_pos 18)) _ _ rhos) _.
  exact: (@ler_wpM2r R _ (ltW s0) _ _ (scale_mono 18%N 20%N (erefl true))).
have small18 : scale 18*rho < r0 := lt_le_trans (le_lt_trans near ssr) r0_bound.
have small10 : scale 8*(scale 10*rho) < r0 by rewrite mulrA -exprD.
have positive10 := mulr_gt0 (scale_pos 10) rho0.
apply: le_trans (beta_xi rho rho0 small18) _.
have factor0 : 0 <= C^-1*kappa by rewrite mulr_ge0 ?invr_ge0 ?ltW.
apply: le_trans (@ler_wpM2l R _ factor0 _ _ (xi_zeta _ positive10 small10)) _.
have move_factor : (C^-1*kappa)*(C*zeta (scale 10*rho)) = kappa*zeta (scale 10*rho).
  by rewrite [C^-1*kappa]mulrC -mulrA [C^-1*(C* _)]mulrA mulVf ?(gt_eqF C0) ?mul1r.
rewrite move_factor; apply: (@ler_wpM2l R _ (ltW k0)).
have ten_twenty : scale 10*rho <= scale 20*s.
  apply: le_trans _ near.
  exact: (@ler_wpM2r R _ (ltW rho0) _ _ (scale_mono 10%N 18%N (erefl true))).
have local_bound : forall t, 0 < t <= scale 10*rho -> beta t <= B.
  by move=> t /andP[t0 t_large]; apply: (bounded _ (andb_true_intro (conj ss0 ssr)));
    rewrite t0 (le_trans t_large ten_twenty).
apply: (@mk2_9_25_decay_supremum_specification (scale 10*rho) B positive10 local_bound).2=> t /andP[t0 tt].
by apply: bounds_large.1; rewrite t0 (le_trans tt ten_twenty).
Qed.

Theorem mk2_9_25_decay_supremum_bound r0 B C kappa :
  0 < r0 -> 0 < C -> 0 < kappa ->
  (forall rho, 0 < rho -> scale 8*rho < r0 -> beta rho <= B) ->
  (forall t, 0 < t -> scale 8*t < r0 -> xi t <= C*zeta t) ->
  (forall rho, 0 < rho -> scale 18*rho < r0 -> beta rho <= C^-1*kappa*xi (scale 10*rho)) ->
  exists r, 0 < r <= 1 /\
    (exists b, forall s, 0 < s < r -> zeta s <= b) /\
    forall s, 0 < scale 20*s < r -> zeta s <= kappa*zeta (scale 20*s).
Proof.
move=> r0_pos C0 k0 beta_bound xi_zeta beta_xi.
have [r [_ result]] := @mk2_9_25_decay_supremum_at_radius r0 B C kappa r0_pos C0 k0 beta_bound xi_zeta beta_xi.
by exists r.
Qed.

End DecaySupremum.
