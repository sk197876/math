(** Kolasiński, Lemma 9.15. Compare the varifold of the carrier
    restricted over a base set with the restricted sum of sheet
    varifolds, using their common approximate tangent. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  cardinality reals ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureCountableClosure MeasureAlmostBasic MeasureSplit
  MeasureNullModification MeasureRestriction MeasureIndexedCover MeasurePushforward NonnegativeSum NonnegativeSumSupport HausdorffMeasure
  RectifiableSetUP CountablyMeasureRectifiableOperations CountablyMeasureRectifiableNullRemainder RadonMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds AllardSetVarifold.
From MK2 Require Import DecaySheetVarifoldLift.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.

Section DecaySheetRestrictedComparison.
Variables (R : realType) (n k : nat) (J : countType).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation H := (@hausdorff_measure R X k).
Variable V : set GB -> \bar R.
Local Notation mu := (varifold_weight V).
Variables (F : J -> set X) (N P C : set X).
Local Notation N' := (N `&` P).
Local Notation T := (pi @^-1` P).
Local Notation W := (fun A : set GB => nonnegative_sum setT (fun j => @set_varifold R n k (F j) A)).

Theorem mk2_9_15_restricted_carrier_comparison :
  (k <= n)%N -> is_rectifiable_varifold V -> (forall j, @is_locally_rectifiable_set R n k (F j)) ->
  (forall j, @is_locally_rectifiable_set R n k (F j `&` P)) ->
  (forall j, F j `<=` N) -> H (N `\` (\bigcup_j F j)) = 0%E ->
  N' `<=` C -> (forall A, (W A <= V A)%E) ->
  @is_locally_rectifiable_set R n k N' /\
  forall A, (@set_varifold R n k N' A <= measure_restrict W T A <=
    measure_restrict V (pi @^-1` C) A)%E.
Proof.
move=> dim rect_V rect_F rect_restr contained omitted small le_W.
have measure_H := @hausdorff_measure_is_measure R X k.
have [measure_mu radon_mu] := allard_3_1 rect_V.1.
pose U := \bigcup_j (F j `&` P).
have cover : U `<=` N' by move=> z [j _ [Fz Pz]]; split=> //; exact: contained j z Fz.
have null : H (N' `\` U) = 0%E.
  apply: (measure_null_subset measure_H _ omitted)=> z [[Nz Pz] outside]; split=> //.
  by move=> [j _ Fz]; apply: outside; exists j.
have measure_U := @measure_measurable_countable_union R X J H measure_H setT
  (fun j => F j `&` P) (countableP _) (fun j _ => (rect_restr j).1).
have measured : measure_measurable H N'.
  have -> : N' = U `|` (N' `\` U).
    apply/seteqP; split=> z.
    - move=> Nz; case: (pselect (U z))=> Uz; [by left|by right; split].
    by move=> [Uz|[Nz _]]; first exact: cover z Uz.
  exact: (@measure_measurable_union R X H measure_H U (N' `\` U) measure_U
    (measure_null_measurable measure_H null)).
have count_cover A : (H (N' `&` A) <= nonnegative_sum setT (fun j => H (F j `&` (P `&` A))))%E.
  have same : H (N' `&` A) = H (U `&` A).
    apply: (measure_null_modification_value measure_H null).
    move=> z outside; split=> [[Nz Az]|[Uz Az]]; last by split=> //; exact: cover z Uz.
    split=> //; apply: contrapT=> nUz; apply: outside; by split.
  rewrite same.
  apply: (@measure_indexed_cover R X J H measure_H _ setT
    (fun j => F j `&` (P `&` A)) (countableP _)).
  by move=> z [[j _ [Fz Pz]] Az]; exists j.
have sigma A : (nonnegative_sum setT (fun j => H (F j `&` A)) <= mu A)%E.
  have order : (W (pi @^-1` A) <= mu A)%E := le_W (pi @^-1` A).
  have -> : nonnegative_sum setT (fun j => H (F j `&` A)) = W (pi @^-1` A).
    apply: nonnegative_sum_ext=> j _.
    change (H (F j `&` A) = varifold_weight (@set_varifold R n k (F j)) A).
    by rewrite (@set_varifold_weight R n k (F j) (rect_F j)).
  exact order.
have le_N A : (H (N' `&` A) <= mu A)%E.
  apply: le_trans (count_cover A) (le_trans _ (sigma A)).
  apply: nonnegative_sum_mono=> j _.
  by apply: (@measure_mono R X H measure_H)=> z [Fz [_ Az]].
have rect_N : @is_locally_rectifiable_set R n k N'.
  split; first exact measured.
  move=> K compact_K; split; last exact: le_lt_trans (le_N K) (radon_compact_finite radon_mu compact_K).
  have count_rect := @countably_measure_rectifiable_countable_union R X J H k setT
    (fun j => (F j `&` P) `&` K) measure_H (countableP _) (fun j _ => ((rect_restr j).2 K compact_K).1).
  apply: (countably_measure_rectifiable_null_remainder count_rect).
  apply: (measure_null_subset measure_H _ null)=> z [[Nz Kz] outside]; split=> //.
  by move=> [j _ Fj]; apply: outside; exists j.
pose G (a : option J) := if a is Some j then F j else N'.
have rect_G a : @is_locally_rectifiable_set R n k (G a) by case: a=> [j|]; [exact: rect_F|exact rect_N].
have le_G a A : (measure_restrict H (G a) A <= mu A)%E.
  case: a=> [j|]; last exact: le_N.
  exact: le_trans (@nonnegative_sum_term R J setT (fun i => H (F i `&` A)) j Logic.I) (sigma A).
have [t [_ [_ lifted]]] := @mk2_9_15_sheet_common_lift R n k V [the countType of option J] G dim rect_V rect_G le_G.
split; first exact rect_N.
move=> A; apply/andP; split.
- pose B := (fun z : X => (z,t z):GB) @^-1` A.
  rewrite (lifted None) /measure_restrict /measure_pushforward.
  have -> : W (T `&` A) = nonnegative_sum setT (fun j => H (F j `&` (P `&` B))).
    apply: nonnegative_sum_ext=> j _.
    by rewrite (lifted (Some j)) /measure_restrict /measure_pushforward.
  exact: count_cover B.
- have supported : W (T `&` A) = W ((pi @^-1` C) `&` (T `&` A)).
    apply: nonnegative_sum_ext=> j _.
    rewrite /set_varifold /set_varifold_preimage; congr (H _).
    apply/seteqP; split=> z [Fz [S [tan yes]]]; split=> //; exists S; split=> //.
    + by split=> //; exact: small z (conj (contained j z Fz) yes.1).
    exact yes.2.
  rewrite /measure_restrict supported.
  apply: le_trans (le_W ((pi @^-1` C) `&` (T `&` A))) _.
  have included : (pi @^-1` C) `&` (T `&` A) `<=` (pi @^-1` C) `&` A.
    by move=> z [Cz [_ Az]].
  exact: (@measure_mono R GB V (varifold_measure rect_V.1) _ _ included).
Qed.

End DecaySheetRestrictedComparison.
