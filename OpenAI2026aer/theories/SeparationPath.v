(** OpenAI (2026), Proposition 4.3. Comparison along a segment
    with the work radius as parameter. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import CoveringFamilyUP MetricClosedBalls.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  RealPower CircularTrigonometryUP CircularTrigonometrySealed RealTrigonometryUP.
From Federer Require Import RealPowerContinuity RealPowerHalfNatural.

From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SeparationPath.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation N := (inner_norm hB).
Local Notation ball := (@metric_closed_ball R V).
Variables (x y : X) (r s : R).

(** Source for [aer_separation_path]: blueprint ct:separated,
    after eq:ct:nearhit-surplus. Move the centre at constant
    speed as the work radius decreases from r to s. *)
Definition aer_separation_path (u : R) :=
  x + (r-u) *: ((r-s)^-1 *: (y-x)).
Local Notation P := aer_separation_path.
Hypotheses (sp : 0 < s) (sr : 2*s <= r) (near : mdist x y <= 2*r).

(** Source for [aer_separation_endpoints]: blueprint ct:separated,
    after eq:ct:nearhit-surplus. *)
Lemma aer_separation_endpoints : P r = x /\ P s = y.
Proof.
have pos : 0 < r-s by move: sp sr; lra.
split; first by rewrite /P subrr scale0r addr0.
by rewrite /P scalerA mulfV ?gt_eqF // scale1r addrC subrK.
Qed.

(** Source for [aer_separation_speed]: blueprint ct:new-matching.
    It suffices to take successive radii with relative
    difference at most one sixteenth of the inner fraction. *)
Lemma aer_separation_speed (u v : R) :
  u <= v -> mdist (P u) (P v) <= 4*(v-u).
Proof.
move=> uv.
have pos : 0 < r-s by move: sp sr; lra.
pose w := (r-s)^-1 *: (y-x).
have speed : N w <= 4.
  rewrite /w inner_normZ gtr0_norm ?invr_gt0 // mulrC ler_pdivrMr //.
  have hi := near.
  rewrite (metric_sym x y) inner_metric_distanceE in hi.
  by move: sr; lra.
have step : P u - P v = (v-u) *: w.
  rewrite /P opprD addrACA subrr add0r -scalerBl.
  by rewrite /w; congr (_ *: _); ring.
rewrite inner_metric_distanceE step inner_normZ ger0_norm ?subr_ge0 // mulrC.
apply: (ler_wpM2r _ speed); by rewrite subr_ge0.
Qed.

(** Source for [aer_separation_path_room]: blueprint
    eq:ct:node-hypotheses and eq:ct:cell-density. The fourfold
    work ball stays in the node. Its distance from y is
    bounded by eight times the current radius. *)
Theorem aer_separation_path_room u :
  s <= u -> u <= r ->
  ball (P u) (4*u) `<=` (ball x (4*r) `&` ball y (8*u)).
Proof.
move=> su ur z hz.
have ax := aer_separation_speed ur.
have ay := aer_separation_speed su.
have [pr ps] := aer_separation_endpoints.
rewrite pr metric_sym in ax; rewrite ps in ay.
change (is_true (mdist (P u) z <= 4*u)) in hz.
split.
- apply: (le_trans (metric_triangle x (P u) z)).
  by lra.
apply: (le_trans (metric_triangle y (P u) z)).
by move: sp; lra.
Qed.
End SeparationPath.
