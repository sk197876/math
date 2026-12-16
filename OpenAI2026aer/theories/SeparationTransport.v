(** OpenAI (2026), Proposition 4.3. The centres and work radii
    for a single chain from a node to a Gaussian cell. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import CoveringFamilyUP MetricClosedBalls.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  RealPower CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP.
From Federer Require Import RealPowerContinuity RealPowerHalfNatural.
From OpenAI2026aer Require Import SeparationPath SeparationSteps.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationTransport.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation ball := (@metric_closed_ball R V).
Local Notation E := (@RealExponential.exponential R).
Variables (x y : X) (r s c T : R).

(** Source for [aer_separation_transport]: blueprint
    eq:ct:majority-overlap and ct:separated after
    eq:ct:nearhit-surplus. The inner radius of a work
    ball of radius u is c times u. The comparison uses
    half of the smaller inner radius. *)
Theorem aer_separation_transport :
  1 <= T -> 0 < c <= 1 -> E (-T) <= s -> 2*s <= r -> r <= 1 ->
  mdist x y <= 2*r ->
  exists (k : nat) (z : nat -> X) (u : nat -> R),
    [ /\ k%:R <= T/(c/16)+1, z 0%N = x /\ u 0%N = r, z k = y /\ u k = s,
      (forall i, s <= u i <= r /\
        ball (z i) (4*u i) `<=` (ball x (4*r) `&` ball y (8*u i))) &
      forall i, let d := c*u i.+1/2 in
        [ /\ 0 < d, 2*d <= c*u i <= 4*d, 2*d <= c*u i.+1 <= 4*d &
           mdist (z i) (z i.+1) <= d ] ].
Proof.
move=> t1 /andP[cp c1] small sr r1 near.
pose a := c/16.
have ap := divr_gt0 cp (ltr0n R 16).
have a2 : a <= 1/2 by rewrite /a; lra.
have sp := lt_le_trans (real_exponential_positive (@RealExponential.laws R) _) small.
have sr' := le_trans (ler_peMl (ltW sp) (ltac:(by rewrite ler1n) : (1 : R) <= 2)) sr.
pose u := @aer_separation_step R r s a.
pose P := @aer_separation_path R m x y r s.
have step := @aer_separation_step_size R r s a sp sr' ap a2.
have [k [first last size]] := @aer_separation_step_count R r s a sr' ap T t1 r1 small.
have [pr ps] := @aer_separation_endpoints R m x y r s sp sr.
exists k,(fun i => P (u i)),u; split=> //.
- by rewrite /P /u first pr.
- by rewrite /P /u last ps.
- move=> i; have [it _ _ _] := step i.
  split=> //.
  exact (@aer_separation_path_room R m x y r s sp sr near _ (andP it).1 (andP it).2).
move=> i d.
have [_ dec close bound] := step i.
have [next _ _ _] := step i.+1.
have up : 0 < u i.+1 := lt_le_trans sp (andP next).1.
have pos := mulr_gt0 cp up.
have low := ler_wpM2l (ltW cp) dec.
have hi := ler_wpM2l (ltW cp) close.
split.
- exact (divr_gt0 pos (ltr0n R 2)).
- rewrite /d /u; apply/andP; split; nra.
- rewrite /d; apply/andP; split; nra.
rewrite metric_sym.
apply: (le_trans (@aer_separation_speed R m x y r s sp sr near _ _ dec)).
have le := ler_wpM2l (ler0n R 4) bound.
apply: (le_trans le).
by rewrite /d /u /a le_eqVlt; apply/orP; left; apply/eqP; field.
Qed.
End SeparationTransport.
