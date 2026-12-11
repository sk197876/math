(** Allard (1972), 4.2, pp. 434–435. Recover the local
    total variation from compact restrictions of the
    varifold. Their first variations agree where their
    compact carriers contain a neighbourhood. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import EuclideanInnerProduct InnerMetric MeasureUP MeasureBasic
  MeasureRestriction MeasureFamilySupremum MeasureFamilySupremumUP ExtendedRealBoundsUP
  MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardFirstVariationLocality AllardLocalVarifolds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardLocalFirstVariation.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V : set L -> \bar R.
Hypothesis is_V : @allard_local_varifold R n k U V.
Local Notation cut C := (@allard_local_base_cut R n k U V C).

Local Lemma allard_local_base_cut_variation_agreement (C D : set X) :
  compact C -> C `<=` U -> compact D -> D `<=` U ->
  forall A, A `<=` interior C `&` interior D ->
  total_first_variation (cut C) A = total_first_variation (cut D) A.
Proof.
move=> compact_C sub_C compact_D sub_D A sub_A.
have is_cut_C := allard_local_base_cut_varifold is_V compact_C sub_C.
have is_cut_D := allard_local_base_cut_varifold is_V compact_D sub_D.
pose G := interior C `&` interior D.
have open_G : open G := openI (open_interior C) (open_interior D).
apply: (@allard_first_variation_locality R n k (cut C) (cut D) G
  is_cut_C is_cut_D open_G _ A sub_A).
move=> B sub_B.
have sub_BC : B `<=` pi @^-1` C.
  move=> z hz; change (C z.1).
  exact: (@interior_subset X C z.1 (sub_B z hz).1).
have sub_BD : B `<=` pi @^-1` D.
  move=> z hz; change (D z.1).
  exact: (@interior_subset X D z.1 (sub_B z hz).2).
by rewrite (allard_local_base_cut_agreement V sub_BC)
  (allard_local_base_cut_agreement V sub_BD).
Qed.

Local Notation cores := [set C : set X | compact C /\ C `<=` U].
Local Notation variation C := (measure_restrict (total_first_variation (cut C)) (interior C)).

Definition allard_local_total_first_variation : set X -> \bar R :=
  measure_family_supremum cores (fun C => variation C).

Theorem allard_local_total_first_variation_is_measure :
  is_measure allard_local_total_first_variation.
Proof.
apply: measure_family_supremum_is_measure.
- by exists set0; split; [exact: compact0 | exact: sub0set].
- move=> C [compact_C sub_C]; apply: measure_restrict_is_measure.
  exact: (total_first_variation_is_measure (allard_local_base_cut_varifold is_V compact_C sub_C)).
Qed.

Theorem allard_local_total_first_variationE (C A : set X) :
  compact C -> C `<=` U -> A `<=` interior C ->
  allard_local_total_first_variation A = total_first_variation (cut C) A.
Proof.
move=> compact_C sub_C sub_A.
have value_C : variation C A = total_first_variation (cut C) A.
  rewrite /measure_restrict; congr (total_first_variation (cut C) _).
  by apply/seteqP; split=> x; [case|move=> hx; split; first exact: sub_A].
apply/eqP; rewrite eq_le; apply/andP; split.
- apply: (extended_real_supremum_least (measure_family_supremum_specification _ _ _)).
  move=> a [D [[compact_D sub_D] ->]].
  have local_sub : interior D `&` A `<=` interior C `&` interior D.
    by move=> x [hd ha]; split; first exact: sub_A.
  rewrite /measure_restrict -(allard_local_base_cut_variation_agreement
    compact_C sub_C compact_D sub_D local_sub).
  by apply: total_first_variation_mono=> x [_ hx].
- rewrite -value_C.
  exact: (@measure_family_supremum_component R X (set X) cores
    (fun D => variation D) C A (conj compact_C sub_C)).
Qed.

End AllardLocalFirstVariation.
