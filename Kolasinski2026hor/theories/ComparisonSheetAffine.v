(** Kolasiński, Lemma 9.3. Enumerate the active sheets and subtract
    the smooth height from their approximate affine model. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  NormDifferentialUP ApproximateDifferentialUP EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP MeasureAlmostBasic
  CountingMeasure LipschitzUP.
From Menne2010 Require Import MultiplePoints MatchingMetric AffineMultiplePoints LipschitzApproximateAffine ActiveSheetCount.
From MK2 Require Import ComparisonMultiplePointTranslation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonSheetAffine.
Variables (R : realType) (k l Q : nat) (J : countType).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E d := (R_n R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation MP := (menne_multiple_point_space (X l) Q).
Local Notation Leb := (@euclidean_lebesgue_measure R k.+1).
Variables (A W : set (X k.+1)) (D : J -> set (X k.+1)) (u : J -> X k.+1 -> X l).
Variables (f : X k.+1 -> MP) (v : E k.+1 -> E l) (Dv : E k.+1 -> Hom (E k.+1) (E l)).
Local Notation count := (@counting_measure R J).
Local Notation shifted := (fun x => mk2_9_3_translate_multiple_point (-v x) (f x)).
Local Notation active a := [set t | D t a].
Local Notation constants a e := (fun j => u (e j) a-v a).
Local Notation linears a F := (fun j => F j-Dv a).

Theorem mk2_9_3_active_sheet_affine_model :
  A `<=` W -> measure_measurable Leb A ->
  (forall j, measure_measurable Leb (D j) /\ is_metric_lipschitz (D j) (u j)) ->
  (forall x, A x -> forall y, count [set j | D j x /\ u j x = y] = (menne_multiplicity (f x) y)%:R%:E) ->
  (forall x, W x -> has_norm_differential (N k.+1) (N l) W v x (Dv x)) ->
  measure_almost_everywhere_on Leb A [set a |
    exists (e : 'I_Q -> J) (F : 'I_Q -> Hom (E k.+1) (E l)),
      [ /\ injective e, active a = e @` setT,
        (forall j, has_approximate_differential (N l) (D (e j)) (u (e j)) a (F j)),
        menne_approximate_affine_model A shifted a (menne_affine_multiple_point (constants a e) (linears a F)) &
        shifted a = menne_affine_multiple_point (constants a e) (linears a F) 0 ]].
Proof.
move=> included measured_D sheets multiplicity smooth.
have aemodel := @menne_2_5_2_of_sheets R k l Q A f J D u measured_D
  (fun j => (sheets j).1) (fun j => (sheets j).2) multiplicity.
apply: (measure_null_subset (euclidean_lebesgue_is_measure R k.+1) _ aemodel).
move=> a [Aa missing]; split=> //.
move=> [e [F [injective_e active_e individual _ affine]]].
apply: missing.
exists e, F; constructor.
- exact injective_e.
- exact active_e.
- exact individual.
- exact: (@mk2_9_3_translated_affine_model R k.+1 l Q A f W v a (Dv a)
    (fun j => u (e j) a) F included (smooth a (included a Aa)) affine).
have values : f a = menne_qpoint_of_tuple [tuple (u (e j) a) | j < Q].
  apply: menne_qpoint_ext=> y.
  have counted := menne_sheet_tuple_count (fun j => u j a) y injective_e.
  rewrite -active_e (multiplicity a Aa y) in counted.
  by move: counted; case=> /eqP; rewrite eqr_nat=> /eqP.
have model_at_zero : f a = menne_affine_multiple_point (fun j => u (e j) a) F 0.
  rewrite values /menne_affine_multiple_point.
  congr (menne_qpoint_of_tuple _); apply: eq_from_tnth=> j.
  by rewrite !tnth_mktuple (lin0 (hom_linear (F j))) addr0.
have at_zero : -v a = -v a+(-Dv a) 0 by rewrite (lin0 (hom_linear (-Dv a))) addr0.
by rewrite /shifted model_at_zero {1}at_zero mk2_9_3_translate_multiple_point_affine.
Qed.

End ComparisonSheetAffine.
