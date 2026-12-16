(** Simon (1983), Section 7, pp. 43 and 46. In the compactly
    supported chart case, the integral of the weighted coordinate
    divergence vanishes. The pointwise tangential-normal splitting
    then gives the integrated mean-curvature pairing. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness FiniteCoordinates RealNormUP NormClassOneUP SmoothCompactSet
  CompactScalarDirectionalIntegralZero EuclideanDistributionMeasureContext EuclideanLebesgueDimensions
  MeasureUP MeasureIntegralUP MeasureFiniteRealSumIntegral SummableRealFunctionUP SummableRealArithmetic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactChartDivergence.
Variables (R : realType) (m : nat).
Local Notation E := (R_n R m).
Local Notation P := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation L := (@euclidean_lebesgue_measure R m).
Variable K : smooth_compact_set hN setT.
Variables (f : 'I_m -> E -> R^o) (Df : 'I_m -> E -> Hom E R^o).

Lemma simon_7_2_compact_coordinate_divergence :
  (forall i, is_norm_class_one_field N (fun t : R^o => `|t|) setT (f i) (Df i)) ->
  (forall i x, ~ smooth_compact_carrier K x -> f i x = 0) ->
  is_measure_integral L
    (real_total_integrand (fun x => \sum_i Df i x (@coordinate_basis R m i))) 0%E.
Proof.
move=> class_f off_K.
have measure_L := euclidean_lebesgue_is_measure R m.
have vanish i := @compact_scalar_directional_integral_zero R E N hN m
  (@coordinate_basis R m) (@coordinate_basisP R m) L measure_L
  (@euclidean_distribution_measure_borel R m) (@euclidean_distribution_measure_compact_finite R m)
  (@euclidean_distribution_measure_translation R m) K (f i) (Df i) (@coordinate_basis R m i)
  (class_f i) (off_K i).
have total := @measure_finite_real_sum_integral R E 'I_m L measure_L (index_enum 'I_m)
  (fun i x => Df i x (@coordinate_basis R m i)) (fun _ => 0%E) (fun _ _ => lexx _) (fun i _ => vanish i).
rewrite big1 in total; last by move=> i _.
exact: total.
Qed.
End CompactChartDivergence.

Section IntegratedSplit.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).

Lemma simon_7_6_integrated_split (divergence tangent pairing : X -> R) h :
  is_measure mu ->
  (forall x, divergence x = tangent x - pairing x) ->
  is_measure_integral mu (real_total_integrand tangent) 0%E ->
  is_measure_integral mu (real_total_integrand pairing) h%:E ->
  is_measure_integral mu (real_total_integrand divergence) (-h)%:E.
Proof.
move=> measure_mu split_pointwise zero integral.
have difference := @real_total_integral_subtract R X mu measure_mu tangent pairing 0 h zero integral.
have equality := funext split_pointwise.
by rewrite equality -sub0r.
Qed.
End IntegratedSplit.
