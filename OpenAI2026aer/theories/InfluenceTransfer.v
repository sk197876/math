(** OpenAI (2026), Proposition 7.3, blueprint ce:center.
    Transfer of the volume density in horizontal coordinates to the centre. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic.
From Federer Require Import HausdorffMeasure HausdorffRestrictedLipschitz
  LipschitzUP EuclideanHausdorffLebesgue EuclideanLebesgueDimensions
  EuclideanBallVolume EuclideanClosedBallVolume.
From OpenAI2026aer Require Import FailureTent InitialInfluence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InfluenceTransfer.
Variables (R : realType) (m n : nat).
Local Notation IP k := (@euclidean_inner_productP R k).
Local Notation N k := (inner_norm (IP k)).
Local Notation X k := (inner_metric_space (IP k)).
Local Notation B := (@metric_closed_ball R (X m)).
Local Notation H := (@hausdorff_measure R (X n) m).
Local Notation omega := (euclidean_unit_ball_volume R m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Variables (S : set (X n)) (s : X n -> R).
Variables (E : set (X m)) (f : X m -> X n) (u : X n -> X m).
Variables (A D b : R).
Local Notation ball r := (S `&` [set y | s y < r^+2]).
Hypotheses (ap : 0 < A) (dp : 0 < D) (bp : 0 < b)
  (lip : is_metric_lipschitz_bound E f D)
  (chart : forall r, 0 < r <= b -> forall y, ball r y ->
    [ /\ E (u y), f (u y) = y & N m (u y) <= A*r ]).

(** Source for [aer_base_volume_transfer]: blueprint ce:center,
    after eq:ce:smallfailure. Use the Lipschitz chart on its
    actual domain. The set in horizontal coordinates is arbitrary. *)
Lemma aer_base_volume_transfer (r : R) (Z : set (X m)) :
  0 < r <= b ->
  (H (ball r `&` (u @^-1` Z)) <= (D^+m)%:E*vol (Z `&` B 0%R (A*r)%R))%E.
Proof.
move=> rr.
pose Y := Z `&` B 0 (A*r).
have sub : ball r `&` (u @^-1` Z) `<=` f @` (E `&` Y).
  move=> y [by0 zy].
  have [ey fixy bound] := @chart r rr y by0.
  exists (u y)=> //; split=> //; split=> //.
  by rewrite /metric_closed_ball /= inner_metric_distanceE sub0r inner_normN.
have hm := @hausdorff_measure_is_measure R (X n) m.
have first := @hausdorff_lipschitz_on_bound R (X m) (X n) E f D m (E `&` Y)
  lip (@subIsetl _ _ _).
apply: (le_trans (measure_mono hm sub) (le_trans first _)).
rewrite (@euclidean_hausdorff_spherical_lebesgue R m (E `&` Y)).1.
have d0 : (0 <= (D^+m)%:E)%E by rewrite lee_fin exprn_ge0 ?ltW.
exact (lee_wpmul2l d0 (measure_mono (euclidean_lebesgue_is_measure R m) (@subIsetr _ E Y))).
Qed.

(** Source for [aer_reference_ball_volume]: blueprint in:bootstrap,
    after eq:in:largefrequency. Bound the reference volume on the
    same ball as the height. *)
Lemma aer_reference_ball_volume (r : R) :
  0 < r <= b -> (H (ball r) <= (D^+m*omega*A^+m*r^+m)%:E)%E.
Proof.
move=> rr.
have step := aer_base_volume_transfer [set: X m] rr.
rewrite preimage_setT setIT setTI in step.
have d0 : (0 <= (D^+m)%:E)%E by rewrite lee_fin exprn_ge0 ?ltW.
apply: (le_trans step (le_trans (lee_wpmul2l d0
  (@euclidean_closed_ball_volume_upper R m 0 (A*r) (ltW (mulr_gt0 ap (andP rr).1)))) _)).
by rewrite -EFinM lee_fin exprMn !mulrA.
Qed.

(** Source for [aer_base_influence_density]: blueprint ce:center,
    eq:ce:influence, and in:finish, eq:in:influencemass. Keep the
    inner radius l times r and the normalisation by r to the power m. *)
Theorem aer_base_influence_density (F : set (X m * R)) (K l e : R) :
  aer_failure_limits F K -> 0 < l -> 0 < e -> exists d, 0 < d /\
    forall r, 0 < r <= d ->
      (H (ball (l*r) `&` (u @^-1` aer_influence F)) <= (e*r^+m)%:E)%E.
Proof.
move=> [_ _ _ density] lp ep.
pose C := A * l.
have cp := mulr_gt0 ap lp.
have dpm := exprn_gt0 m dp.
have cpm := exprn_gt0 m cp.
have [delta [pos small]] := density _ (divr_gt0 (divr_gt0 ep dpm) cpm).
exists (Num.min (b/l) (delta/C)); split; first by rewrite lt_min !divr_gt0.
move=> r; rewrite le_min=> /andP[rp /andP[rb rd]].
have bound : 0 < l*r <= b by rewrite (mulr_gt0 lp rp) /= mulrC -ler_pdivlMr.
have bound' : 0 < A*(l*r) <= delta.
  by rewrite mulrA (mulr_gt0 cp rp) /= mulrC -ler_pdivlMr.
have d0 : (0 <= (D^+m)%:E)%E by rewrite lee_fin ltW.
apply: (le_trans (aer_base_volume_transfer (aer_influence F) bound)
  (le_trans (lee_wpmul2l d0 (small _ bound')) _)).
rewrite -EFinM lee_fin [A*(l*r)]mulrA [(A * l*r)^+m]exprMn.
rewrite [e/D^+m/(A * l)^+m*_]mulrA divfK ?(gt_eqF cpm) //.
by rewrite mulrA [D^+m*_]mulrC divfK ?(gt_eqF dpm).
Qed.

End InfluenceTransfer.
