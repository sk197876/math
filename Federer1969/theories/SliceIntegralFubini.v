(** Federer (1969), 4.3.6, p. 443: pass from almost all
    sections of the joint integrality condition to almost all
    parameters. Apply Fubini to its measurable complement. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import EuclideanInnerProduct InnerMetric GrassmannAbbreviations
  EuclideanBlockCoordinates EuclideanBlockMeasure EuclideanLebesgueDimensions
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  MeasurePushforward PushforwardMeasurableSets MeasureIntegralUniqueness
  MeasureConullZeroIntegral PartialFunctionBasic ProductMeasure ProductSections
  ProductSetFubini ProductNullSections CountablyMeasurableUP
  CountablyMeasurableSubsets CountablyMeasurableProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

(** Source for [slice_integral_fubini]: the product step in the induction
    of Federer 4.3.6, p. 443, using Fubini (2.6.2(3), pp. 115–117)
    under the Euclidean block identification (2.6.5, p. 120). *)
Lemma slice_integral_fubini (R : realType) n v (P : set (R_n R (n + v)))
    (Q : set (R_n R n * R_n R v)) :
  measure_measurable (@euclidean_lebesgue_measure R (n + v)) P ->
  measure_almost_everywhere
    (product_measure (euclidean_lebesgue_is_measure R n)
      (euclidean_lebesgue_is_measure R v))
    [set p | Q p -> P (@euclidean_block_join R n v p)] ->
  measure_almost_everywhere (@euclidean_lebesgue_measure R n)
    [set y | measure_almost_everywhere (@euclidean_lebesgue_measure R v)
      (product_vertical_section Q y)] ->
  measure_almost_everywhere (@euclidean_lebesgue_measure R (n + v)) P.
Proof.
move=> hP hImp hQ.
pose ha := euclidean_lebesgue_is_measure R n.
pose hb := euclidean_lebesgue_is_measure R v.
pose prod := product_measure ha hb.
pose hp := product_measure_is_measure ha hb.
pose J := @euclidean_block_join R n v.
pose S := @euclidean_block_split R n v.
pose A := J @^-1` P.
have hPre : S @^-1` A = P.
  apply/seteqP; split=> x; by rewrite /A /J /S /= euclidean_block_splitK.
have hA : measure_measurable prod A.
  rewrite /prod -euclidean_block_measure.
  apply: pushforward_measurable_from_preimage.
  by change (measure_measurable (@euclidean_lebesgue_measure R (n + v))
    (S @^-1` A)); rewrite hPre.
have hBad := product_null_vertical_sections hImp.
have hSec : measure_almost_everywhere (@euclidean_lebesgue_measure R n)
    [set y | measure_almost_everywhere (@euclidean_lebesgue_measure R v)
      (product_vertical_section A y)].
  apply: (measure_almost_everywhere_mono ha _
    (measure_almost_everywhere_and ha hBad hQ))=> y [hy hz].
  apply: (measure_almost_everywhere_mono hb _ (measure_almost_everywhere_and hb hy hz)).
  move=> z [hGood hQz].
  exact: (hGood hQz).
have hCount : measure_countably_measurable prod (~` A).
  apply: (measurable_subset_countably_measurable hp
    (measure_measurable_complement hA) (fun _ _ => Logic.I)).
  exact: product_whole_countably_measurable
    (euclidean_lebesgue_countably_measurable R n)
    (euclidean_lebesgue_countably_measurable R v).
have hInt := (product_set_fubini hCount).2.2.1.
have hZero : prod (~` A) = 0.
  apply: (measure_integral_unique hInt).
  exact: (@measure_almost_zero_integral R _ _ ha
    (partial_function_total (fun y => @euclidean_lebesgue_measure R v
      (product_vertical_section (~` A) y))) hSec).
have hNot : S @^-1` (~` A) = ~` P.
  apply/seteqP; split=> x.
  - change (~ ((S @^-1` A) x) -> ~ P x).
    by rewrite hPre.
  - change (~ P x -> ~ ((S @^-1` A) x)).
    by rewrite hPre.
rewrite /measure_almost_everywhere -hNot.
by move: hZero; rewrite /prod -euclidean_block_measure /measure_pushforward.
Qed.
