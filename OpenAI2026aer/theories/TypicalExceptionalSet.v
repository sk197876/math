(** OpenAI (2026), proof of Theorem 1.1. Remove the exceptional set in
    the two assertions of eq:ce:typical before considering regularity. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric MetricSubsetBackground HausdorffMeasure MeasureSupport
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureNullModification.
From Allard Require Import AllardGrassmann AllardVarifolds AllardCompactnessStatement
  AllardLocalVarifolds AllardLocalIntegralDensity AllardLocalFirstVariation.
From OpenAI2026aer Require Import RegularityStatement SupportNullSets TypicalPoints.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TypicalExceptionalSet.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Variable V : set (@metric_subset R GB (pi @^-1` U)) -> \bar R.
Local Notation mu := (local_varifold_weight V).
Local Notation S := (U `&` measure_support mu).
Local Notation singular := (@aer_singular_points R n k U V).
Local Notation typical := (@aer_typical_point R n k U V).
Local Notation H := (@hausdorff_measure R X k).
Hypotheses (dimension : (0 < k <= n)%N) (open_U : open U)
  (integral_V : is_local_integral_varifold V)
  (stationary : @allard_local_total_first_variation R n k U V U = 0%E).

(** Source for [aer_atypical_support_null]: blueprint thm:main, the last
    paragraph. No measurability of the exceptional set is required. *)
Theorem aer_atypical_support_null :
  mu (S `\` typical) = 0%E /\ H (S `\` typical) = 0%E.
Proof.
have ae := @aer_typical_points_ae R n k U V dimension open_U integral_V stationary.
have null : mu (S `\` typical) = 0%E.
  apply: (measure_null_subset (local_varifold_weight_is_measure integral_V.1) _ ae).
  by move=> x [_ bad].
split=> //.
apply: (@aer_support_weight_null_hausdorff_null R n k U V _ open_U integral_V stationary _ null).
by move=> x [sx _].
Qed.

(** Source for [aer_singular_measure_on_typical_points]: blueprint
    thm:main. Both outer measures of the singular set are unchanged
    on imposing the hypotheses of ce:new-typical. *)
Theorem aer_singular_measure_on_typical_points :
  mu singular = mu (singular `&` typical) /\
  H singular = H (singular `&` typical).
Proof.
have [weight_null hausdorff_null] := aer_atypical_support_null.
have same x : ~ (S `\` typical) x -> (singular x <-> (singular `&` typical) x).
  move=> outside; split; last by move=> [sx _].
  move=> sx; split=> //; apply: contrapT=> bad; exact: outside (conj sx.1 bad).
split.
- exact: (@measure_null_modification_value R X mu
    (local_varifold_weight_is_measure integral_V.1) _ _ _ weight_null same).
exact: (@measure_null_modification_value R X H
  (@hausdorff_measure_is_measure R X k) _ _ _ hausdorff_null same).
Qed.
End TypicalExceptionalSet.
