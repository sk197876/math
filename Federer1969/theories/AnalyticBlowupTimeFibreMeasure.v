(** Federer (1969), 4.3.18, p. 459. The spatial projection
    carries each fixed time level isometrically onto the spatial
    Euclidean space and transports the actual Hausdorff measure. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom InnerNorm InnerMetric GrassmannAbbreviations EuclideanInnerProduct
  EuclideanBlockNorms EuclideanBlockLinearMaps EuclideanOneCoordinate
  HausdorffMeasure HausdorffIsometricEmbedding MeasureRestriction MeasurePushforward
  SliceRectifiableDifferential AnalyticCurrentBlowupMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupTimeFibreMeasure.
Variable R : realType.
Variable n : nat.
Local Notation d := (1+n)%N.
Local Notation X i := (R_n R i).
Local Notation T i := (inner_metric_space (@euclidean_inner_productP R i)).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation I := (@euclidean_last_injection_map R 1 n).
Local Notation e := (@euclidean_one_embed R).
Local Notation J := (@analytic_blowup_pair R n).
Local Notation p := (@analytic_blowup_time R n).
Local Notation q := (@analytic_blowup_space R n).

(** Source for [analytic_blowup_time_level_image]: the exact
    time level in the slice display in Federer 4.3.18, p. 459. *)
Lemma analytic_blowup_time_level_image t :
  [set w : X d | p w=t] = (J t) @` (@setT (X n)).
Proof.
apply/seteqP; split=> w.
- move=> hw; exists (q w); first exact: Logic.I.
  by rewrite -hw analytic_blowup_pair_eta.
- by move=> [x _ <-]; exact: analytic_blowup_pair_time.
Qed.

(** Source for [analytic_blowup_time_fibre_isometry]: the
    spatial projection in Federer 4.3.18, p. 459 has metric
    restriction inverse x ↦ (t,x) on each fixed time level. *)
Lemma analytic_blowup_time_fibre_isometry t (x y : T n) :
  @mdist R (T d) (J t x) (J t y) = @mdist R (T n) x y.
Proof.
have eJ z : J t z = @euclidean_first_injection_map R 1 n (e t) + I z :=
  @slice_rectifiable_join_split R 1 n (e t) z.
rewrite !inner_metric_distanceE !eJ opprD addrACA subrr add0r -linearB.
exact: (@euclidean_last_injection_norm R 1 n _).
Qed.

(** Source for [analytic_blowup_time_fibre_measure]: the
    Hausdorff measure identity under q on the level set in
    Federer 4.3.18, p. 459, by 2.10.11, p. 176. *)
Theorem analytic_blowup_time_fibre_measure t m (B : set (X n)) :
  measure_pushforward q (measure_restrict (@hausdorff_measure R (T d) m) ((J t) @` B)) =
    measure_restrict (@hausdorff_measure R (T n) m) B.
Proof.
apply: funext=> A.
rewrite /measure_pushforward /measure_restrict.
have eB : ((J t) @` B) `&` (q @^-1` A) = (J t) @` (B `&` A).
  apply/seteqP; split=> w.
  - move=> [[x hx <-] hq]; exists x; last reflexivity.
    change (A (q (J t x))) in hq.
    by split=> //; rewrite -[x](analytic_blowup_pair_space t x).
  - move=> [x [hB hA] <-]; split; first by exists x.
    by change (A (q (J t x))); rewrite analytic_blowup_pair_space.
rewrite eB.
exact: (@hausdorff_isometric_embedding_invariance R (T n) (T d) (J t) q
  (@analytic_blowup_pair_space R n t) (@analytic_blowup_time_fibre_isometry t) m (B `&` A)).
Qed.

(** Source for [analytic_blowup_time_fibre_inclusion_measure]:
    the inverse image statement for (t,x) ↦ x on the time
    level of Federer 4.3.18, p. 459. *)
Lemma analytic_blowup_time_fibre_inclusion_measure t m :
  measure_pushforward (J t) (@hausdorff_measure R (T n) m) =
    measure_restrict (@hausdorff_measure R (T d) m) [set w | p w=t].
Proof.
apply: funext=> A.
rewrite /measure_pushforward /measure_restrict -(@hausdorff_isometric_embedding_invariance
  R (T n) (T d) (J t) q (@analytic_blowup_pair_space R n t)
  (@analytic_blowup_time_fibre_isometry t) m (J t @^-1` A)).
congr (@hausdorff_measure R (T d) m _).
apply/seteqP; split=> w.
- by move=> [x hx <-]; split; [exact: analytic_blowup_pair_time|exact hx].
- move=> [ht hw]; exists (q w).
  + by change (A (J t (q w))); rewrite -ht analytic_blowup_pair_eta.
  + by rewrite -ht analytic_blowup_pair_eta.
Qed.
End AnalyticBlowupTimeFibreMeasure.
