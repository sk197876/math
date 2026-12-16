(** OpenAI (2026), Lemma 2.7. The exceptional set at an
    energy level is defined without choosing any lists. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic.
From Federer Require Import IndexedBallSelection EuclideanMetricSeparability
  BallCoverMeasureBounds.

From OpenAI2026aer Require Import DescentScale DescentCover DescentGeometry.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DescentEnergy.
Variables (R : realType) (m : nat) (X : choiceType).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation B := (@metric_open_ball R Y).
Local Notation C := (@metric_closed_ball R Y).
Variable psi : Y -> X.
Local Notation patch y r := (psi @` (B y r)).
Variables (tau nu : set X -> \bar R).
Hypotheses (mt : is_measure tau) (mn : is_measure nu).
Variables (a : Y) (b s d t M : R).
Local Notation A := (B a (4*s)).
Local Notation root := (B a (s/2)).
Local Notation r := (aer_scale_radius b s).
Local Notation budget := (aer_scale_budget m b d).
Local Notation z y := (aer_scale_centre a y).
Local Notation cost := (M*b^+m).
Hypotheses (large : 40 <= b) (sp : 0 < s) (dn : 0 <= d)
  (total : (tau (psi @` A) <= (d*s^+m)%:E)%E).

(** Source for [aer_energy_crossings]: blueprint lt:config,
    eq:lt:increment-two. At each exceptional centre we ask for
    one radius carrying the stated energy and mass bounds. *)
Definition aer_energy_crossings (u : R) : set Y :=
  [set y | exists v : R, [ /\ 0 < v <= s, B y (4*v) `<=` A,
    ((u*v^+m)%:E <= tau (patch y (4*v)))%E &
    (nu (psi @` C y (5*(4*v))) <= (cost*v^+m)%:E)%E ]].

(** Source for [aer_crossings_bound]: blueprint lt:config,
    eq:lt:config-moment. Only the open images carrying the
    energy must be measurable. *)
Lemma aer_crossings_bound (u : R) :
  (forall x y, A x -> A y -> psi x = psi y -> x = y) ->
  (forall y v, B y v `<=` A -> measure_measurable tau (patch y v)) ->
  0 <= M -> 0 < u ->
  (nu (psi @` aer_energy_crossings u) <= (cost*(d/u)*s^+m)%:E)%E.
Proof.
move=> inj meas m0 up.
have bn : 0 <= b := le_trans (ler0n R 40) large.
have cn := mulr_ge0 m0 (exprn_ge0 m bn).
exact (aer_crossing_measure mt mn inj meas up cn total
  (fun y (ey : aer_energy_crossings u y) => ey)).
Qed.

(** Source for [aer_child_mass]: blueprint lt:config,
    eq:lt:increment-two. A mass bound on the parent supplies
    the fivefold mass bound needed at the next generation. *)
Lemma aer_child_mass (y : Y) i :
  root y -> (nu (patch (z y i) (r i)) <= (M*(r i)^+m)%:E)%E ->
  (nu (psi @` C y (5*(4*r i.+1))) <= (cost*(r i.+1)^+m)%:E)%E.
Proof.
move=> inside hi.
have sub : psi @` C y (5*(4*r i.+1)) `<=` patch (z y i) (r i).
  move=> x [w cw <-]; exists w=> //; exact (aer_branch_fivefold large sp inside cw).
rewrite -mulrA -exprMn (aer_radius_parent s large).
exact (le_trans (measure_mono mn sub) hi).
Qed.

(** Source for [aer_child_energy]: blueprint lt:config,
    eq:lt:increment-sup. Use the smaller of the two bounds as
    selection energy. If both bounds reach the stopping
    threshold the parent radius already suffices. *)
Lemma aer_child_energy (y : Y) i u :
  root y -> 0 <= u ->
  (t <= u \/ ~ aer_energy_crossings u y) ->
  (nu (patch (z y i) (r i)) <= (M*(r i)^+m)%:E)%E ->
  (t <= budget i.+1 /\ t <= u) \/
  exists e : R, [ /\ 0 <= e <= budget i.+1, e <= t, e <= u &
    (tau (patch y (4*r i.+1)) <= (e*(r i.+1)^+m)%:E)%E ].
Proof.
move=> inside un outside hi.
have ba : B y (4*r i.+1) `<=` A :=
  @aer_branch_enclosure R m b s a y large sp inside i.+1.
have sub : patch y (4*r i.+1) `<=` psi @` A.
  by move=> x [w bw <-]; exists w=> //; exact (ba _ bw).
have bp : 0 < b by apply: (lt_le_trans _ large); rewrite ltr0n.
have low := mulr_ge0 (exprn_ge0 i.+1 (exprn_ge0 m (ltW bp))) dn.
have global : (tau (patch y (4*r i.+1)) <= (budget i.+1*(r i.+1)^+m)%:E)%E.
  rewrite (aer_scale_budget_identity m s d _ bp).
  exact (le_trans (measure_mono mt sub) total).
case: (leP t (Num.min (budget i.+1) u))=> stop.
- left; by rewrite le_min in stop; exact (andP stop).
right; exists (Num.min (budget i.+1) u); split.
- by rewrite le_min low un ge_min lexx.
- exact (ltW stop).
- by rewrite ge_min lexx orbT.
case: (lerP (budget i.+1) u)=> cmp; first exact global.
rewrite leNgt; apply/negP=> later.
have ut : u < t by apply: (le_lt_trans _ stop); rewrite le_min (ltW cmp) lexx.
case: outside=> [tu|ne]; first by move: ut; rewrite ltNge tu.
apply: ne; exists (r i.+1); split=> //.
- exact (aer_radius_range large sp _).
- exact (ltW later).
exact (aer_child_mass inside hi).
Qed.
End DescentEnergy.
