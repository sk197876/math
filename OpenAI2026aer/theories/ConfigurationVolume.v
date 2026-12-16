(** OpenAI (2026), Lemma 2.7. Transfer an exceptional
    proportion to the reference surface. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric RealNormUP NormMetric HilbertFormCompactness
  NormCoordinateSystemUP HausdorffMeasure MeasureUP MeasureBasic
  MeasurePushforward MeasureRestriction MeasureScaleIntegral MeasureSplit.
From OpenAI2026aer Require Import CompactCoordinates.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ConfigurationVolume.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V).
Hypothesis chart : is_norm_coordinate_system GV GN S W A phi psi 2%N.
Variable P : set X.
Hypothesis pa : P `<=` A.
Local Notation D := (psi @` P).

Local Notation Ha := (@hausdorff_measure R Y m).
Local Notation mu := (measure_pushforward (phi : Y -> X) (measure_restrict Ha D)).

(** Source for [aer_configuration_volume]: blueprint lt:config,
    majority assertion. Both measures on the chart have the
    same normalisation. No measurability of the exceptional
    set is needed. *)
Lemma aer_configuration_volume (B : set X) (F : Y -> Prop) (s delta v : R) :
  B `<=` P -> 0 < s ->
  measure_scale (s^+m)^-1 mu B = v%:E ->
  (measure_scale (s^+m)^-1 mu (B `&` [set x | F (psi x)]) <= (delta*v)%:E)%E ->
  (Ha ((psi @` B) `&` F) <= delta%:E * Ha (psi @` B))%E.
Proof.
move=> bp sp.
rewrite /measure_scale (aer_compact_coordinate_mass chart pa)
  (aer_compact_coordinate_mass chart pa).
have full : P `&` B = B by apply/seteqP; split=> [x [_ bx]|x bx] //; split; [exact (bp x bx)|].
have sub : psi @` (P `&` (B `&` [set x | F (psi x)])) = (psi @` B) `&` F.
  apply/seteqP; split.
  - by move=> y [x [_ [bx ok]] <-]; split=> //; exists x.
  move=> y [[x bx <-] ok]; by exists x=> //; split; [exact (bp x bx)|split].
rewrite full sub=> eq low.
have rp := exprn_gt0 m sp.
have rn : (0 <= (s^+m)%:E)%E by rewrite lee_fin ltW.
rewrite EFinM -eq muleCA in low.
have le := lee_wpmul2l rn low.
by rewrite !muleA -EFinM (mulfV (lt0r_neq0 rp)) !mul1e in le.
Qed.
End ConfigurationVolume.
