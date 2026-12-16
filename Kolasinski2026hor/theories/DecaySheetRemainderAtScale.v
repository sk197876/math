(** Kolasiński, Lemmas 9.15 and 9.16. Construct the omitted
    weight for the actual sum of sheet varifolds. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MeasureUP MeasureBasic MeasureRestriction MeasureSum MeasurePushforward NonnegativeSum NonnegativeSumSupport
  RadonMeasureUP HausdorffMeasure.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableVarifolds AllardSetVarifold.
From MK2 Require Import DecaySheetRemainder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.

Section DecaySheetRemainderAtScale.
Variables (R : realType) (n k : nat) (J : countType).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable V : set GB -> \bar R.
Local Notation mu := (varifold_weight V).
Variables (F : J -> set X) (G C : set X).
Local Notation W := (fun A : set GB => nonnegative_sum setT (fun j => @set_varifold R n k (F j) A)).
Local Notation sigma := (varifold_weight W).
Local Notation remainder := (measure_restrict mu (~` G)).

Theorem mk2_9_15_sheet_omitted_weight :
  is_varifold V -> (forall j, @is_locally_rectifiable_set R n k (F j)) ->
  compact C -> G `<=` C -> (forall j, F j `<=` G) ->
  (forall A, (W A <= V A)%E) -> measure_measurable mu G -> sigma G = mu G ->
  [ /\ is_measure remainder, (forall A, (remainder A <= mu A)%E), remainder G = 0%E &
    forall A, measure_measurable mu A -> mu A = (sigma A+remainder A)%E ].
Proof.
move=> is_V rect_F compact_C contained sheet_G order measured_G equal_G.
have [measure_mu radon_mu] := allard_3_1 is_V.
have measure_W : is_measure W.
  apply: (@measure_sum_is_measure R GB J setT (fun j => @set_varifold R n k (F j)) W _ (fun A => erefl)).
  by move=> j _; exact: varifold_measure (@set_varifold_is_varifold R n k (F j) (rect_F j)).
have measure_sigma := measure_pushforward_is_measure pi measure_W.
have finite_G := le_lt_trans (measure_mono measure_mu contained) (radon_compact_finite radon_mu compact_C).
have supported A : sigma A = sigma (G `&` A).
  rewrite /varifold_weight /measure_pushforward; apply: nonnegative_sum_ext=> j _.
  change (varifold_weight (@set_varifold R n k (F j)) A = varifold_weight (@set_varifold R n k (F j)) (G `&` A)).
  rewrite !(@set_varifold_weight R n k (F j) (rect_F j)) /measure_restrict.
  congr (@hausdorff_measure R X k _).
  by apply/seteqP; split=> z [Fz Az]; split=> //; [split; first exact: sheet_G j z Fz|exact: Az.2].
exact: (@mk2_9_15_omitted_weight_on_measurable_sets R X mu sigma G
  measure_mu measure_sigma measured_G finite_G (fun A => order (pi @^-1` A)) supported equal_G).
Qed.

End DecaySheetRemainderAtScale.
