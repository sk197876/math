(** OpenAI (2026), Proposition 7.3, blueprint ce:center.
    Covering the region of influence by balls charged to the defect. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic.
From Federer Require Import IndexedBallSelection EuclideanMetricSeparability
  BallCoverMeasureBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChargedCover.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Variables (mu vol : set X -> \bar R).
Hypotheses (mm : is_measure mu) (mv : is_measure vol)
  (meas : forall x r, measure_measurable mu (B x r)).
Variable D : R.
Hypotheses (d0 : 0 <= D)
  (growth : forall x r, 0 < r -> (vol (B x r) <= (D*r^+m)%:E)%E).

(** Source for [aer_charged_cover]: blueprint ce:center,
    eq:ce:smallfailure to eq:ce:influence. Apply the indexed form
    of Federer 2.8.4 and 2.8.5 to all admissible radii. *)
Theorem aer_charged_cover (T E : set X) (c L : R) :
  0 < c ->
  (forall x, T x -> exists r : R, [ /\ 0 < r <= L, B x r `<=` E &
    ((c*r^+m)%:E <= mu (B x r))%E ]) ->
  (vol T <= (D*5^+m/c)%:E * mu E)%E.
Proof.
move=> cp balls.
pose I := [the choiceType of (X * R)%type].
pose centre := fun i : I => i.1.
pose radius := fun i : I => i.2.
pose F := [set i : I | [ /\ T i.1, 0 < i.2 <= L, B i.1 i.2 `<=` E &
  ((c*i.2^+m)%:E <= mu (B i.1 i.2))%E ]].
have pos i : F i -> 0 < radius i by move=> [_ /andP[hi _] _ _].
have bound : exists M, forall i, F i -> radius i <= M.
  by exists L=> i [_ /andP[_ hi] _ _].
have [J [sub [count [dis [_ cover]]]]] :=
  @indexed_bounded_radius_disjoint_fivefold_cover R X I F centre radius
    (euclidean_metric_separable R m) pos bound.
have inc : T `<=` centre @` F.
  move=> x tx; have [r [rr be low]] := balls x tx.
  by exists (x,r)=> //; split.
have nn : 0 <= D*5^+m/c  := divr_ge0 (mulr_ge0 d0 (exprn_ge0 m (ler0n R 5))) (ltW cp).
apply: (@disjoint_reference_cover_measure_bound R X I mu vol T E J
  (fun i => B (centre i) (radius i)) (fun i => B (centre i) (5*radius i))
  (D*5^+m/c) mm mv nn count (subset_trans inc cover) _ _ dis).
- by move=> i ji; have [_ _ small _] := sub i ji.
- by move=> i ji; exact: meas.
move=> i ji; have [_ /andP[ip _] _ low] := sub i ji.
apply: (le_trans (@growth i.1 (5*i.2) (mulr_gt0 (ltr0n R 5) ip))).
have pn : (0 <= (D*5^+m/c)%:E)%E by rewrite lee_fin.
apply: (le_trans _ (lee_wpmul2l pn low)).
by rewrite -EFinM lee_fin exprMn !mulrA divfK ?(gt_eqF cp).
Qed.

End ChargedCover.
