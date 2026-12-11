(** Federer (1969), 5.2.3, pp. 536–537: continuous fields
    on U are Lebesgue measurable for every restriction to a
    smaller ball, independent of their representatives off U. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerProductUP
  InnerNorm InnerMetric HilbertFormCompactness InnerNormTopologyAdapters
  NormMetric NormClassOneUP NormOpenPreimage EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext MeasureUP MeasureRestriction MeasureAlmostBasic
  MeasurableFunctionUP PartialFunctionBasic PartialFunctionPreimages.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.

(** Source for [elliptic_restricted_continuous_field_measurable]:
    continuity on the original open domain supplies the local
    measurability in Federer 5.2.3, pp. 536–537. Restriction of
    the measure is the operation in 2.1.2, p. 54. *)
Theorem elliptic_restricted_continuous_field_measurable (R : realType) m
    (Y : lmodType R) (C : Y -> Y -> R) (hC : is_inner_product C)
    (U B : set (R_n R m)) (f : R_n R m -> Y) :
  B `<=` U -> norm_class_zero (inner_norm (@euclidean_inner_productP R m))
    (inner_norm hC) U f ->
  is_measure_measurable_function (measure_restrict (@euclidean_lebesgue_measure R m) B)
    (partial_function_total (fun x => (f x : inner_metric_space hC))).
Proof.
move=> hBU hClass.
pose X := R_n R m.
pose T := inner_metric_space (@euclidean_inner_productP R m).
pose NX := inner_norm (@euclidean_inner_productP R m).
pose GX := inner_norm_real_norm (@euclidean_inner_productP R m).
pose NY := inner_norm hC.
pose GY := inner_norm_real_norm hC.
pose mu := @euclidean_lebesgue_measure R m.
pose hm := euclidean_lebesgue_is_measure R m.
constructor.
- rewrite partial_function_total_domain.
  exact: measure_almost_everywhere_true (measure_restrict_is_measure hm B).
move=> W hW; rewrite partial_function_total_preimage.
pose V := [set x : T | W (f x)].
pose P := [set x : T | U x /\ W (f x)].
have hOW := (@inner_norm_openP R Y C hC W).1 hW.
have hOP := @norm_class_zero_open_preimage R X Y NX NY GX GY U W f hClass hOW.
have hMP := @euclidean_distribution_measure_open R m P hOP.
have hMeas := @measure_restrict_measurable R T mu B P hMP.
move=> E.
have hInter : B `&` (E `&` V) = B `&` (E `&` P).
  apply/seteqP; split=> x [hx [hE hX]].
  - by split=> //; split=> //; split; first exact: hBU x hx.
  - by split=> //; split=> //; exact: hX.2.
have hDiff : B `&` (E `\` V) = B `&` (E `\` P).
  apply/seteqP; split=> x [hx [hE hX]].
  - by split=> //; split=> //; move=> h; exact: hX h.2.
  - by split=> //; split=> //; move=> h; exact: hX (conj (hBU x hx) h).
change (measure_restrict mu B E = mu (B `&` (E `&` V)) + mu (B `&` (E `\` V)))%E.
by rewrite hInter hDiff; exact: hMeas E.
Qed.
