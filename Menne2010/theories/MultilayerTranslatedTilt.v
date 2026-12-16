(** Menne (2010), proof of Lemma 3.6, p. 382. Translation
    fixes the Grassmann coordinate of a test. The tilt integrals
    of the translated components therefore add with their
    original bounds. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  RealMetricBackground CompactSupportFunctionUP DaniellSpacePushforward HomeomorphismUP EquivariantPushforward
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP MeasurePushforward
  MeasureRestriction MeasureDensity MeasureSubsetIntegral MeasureIntegralUP MeasureUpperIntegralMonotone
  MeasureIntegralBounds MeasureIntegralUniqueness
  RestrictedUpperIntegral PartialFunctionUP PartialZeroExtension PartialExtendedOrderLoci SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries AllardWeakTopology
  AllardVarifoldBlowup AllardLocalVarifoldSimilarity AllardFiniteIntegralSum.
From Menne2010 Require Import MultilayerStatements ConeLowerBoundProof MultilayerTranslatedSum WeakLimitFlatPlanes.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerTranslatedTilt.
Variables (R : realType) (k l j : nat).
Local Notation n := (k+l)%N.
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation KC := (@compactly_supported_continuous_functions R GB).
Variables (O : 'I_j -> set X) (shift : 'I_j -> E) (V : set GB -> \bar R).
Variable T : projection_grassmann R n k.
Local Notation tilt z := (mdist T z.2).
Local Notation W_ := (@menne_translated_piece R n k j O shift V).
Local Notation W := (@menne_translated_sum R n k j O shift V).

Theorem menne_3_6_translated_sum_tilt_test (f : GB -> R) (b : 'I_j -> R) :
  (forall i, open (O i)) -> is_integral_varifold V -> (V setT < +oo)%E ->
  (forall i, (menne_tilt_measure T V (O i) <= (b i)%:E)%E) ->
  KC f -> (forall z, 0 <= f z <= 1) ->
  radon_value W (fun z => f z * tilt z) <= \sum_(i : 'I_j) b i.
Proof.
move=> open_O integral_V finite_V bound compact_f unit_f.
pose phi (z : GB) := f z * tilt z.
have compact_phi := @menne_ambient_tilt_product_compact R k n T f compact_f.
have phi0 z : 0 <= phi z := mulr_ge0 (andP (unit_f z)).1 (mdist_ge0 _ _).
have is_V := integral_V.1.
have piece_data i := @menne_3_6_translated_piece_blowup R n k j O shift V i (open_O i) is_V finite_V.
have is_piece i := (@menne_3_6_translated_piece_integral R n k j O shift V i (open_O i) integral_V finite_V).1.
rewrite /W (@allard_finite_varifold_sum_positive_test R n k j W_ phi is_piece compact_phi phi0).
apply: ler_sum=> i _.
have [is_cut equal] := piece_data i.
pose A := pi @^-1` O i.
pose cut := measure_restrict V A.
pose fs := @allard_bundle_similarity R n k 1 (-shift i).
have homeomorphism := @allard_bundle_similarity_homeomorphism R n k 1 (-shift i) ltr01.
have compact_comp : KC (phi \o fs).
  exact: (@compactly_supported_compose R GB GB fs (homeomorphism_continuous homeomorphism)
    (homeomorphism_with_inverse_proper homeomorphism) phi compact_phi).
rewrite equal (@varifold_blowup_radon_value R n k cut (-shift i) 1 phi is_cut ltr01 compact_phi) expr1n mul1r.
change (radon_value cut (phi \o fs) <= b i).
have integral := radon_value_integral (varifold_measure is_cut) (varifold_radon is_cut) compact_comp.
have value := measure_upper_integral_unique integral.2.1
  (measure_upper_integral_specification cut (real_total_integrand (phi \o fs))).
have open_A : open A := (@continuousP GB X pi).1 (@grassmann_bundle_point_continuous R n k) _ (open_O i).
have measured_A := radon_open_measurable (varifold_radon is_V) open_A.
rewrite -lee_fin value /cut (restricted_upper_integral_zero_extension (varifold_measure is_V) _ measured_A).
apply: le_trans _ (bound i).
rewrite /menne_tilt_measure /measure_pushforward -/A measure_with_density_laws /measure_subset_upper_integral.
apply: (measure_upper_integral_monotone (varifold_measure is_V)).
apply: (measure_almost_everywhere_mono (varifold_measure is_V) _
  (measure_almost_everywhere_true (varifold_measure is_V)))=> z _.
case: (pselect (A z))=> on_A.
- exists ((phi \o fs) z)%:E, (menne_tilt_weight T z)%:E; split.
    by apply/partial_function_zero_extension_graph; left; split=> //; exact/real_total_integrand_graph.
  split; first by apply/partial_function_zero_extension_graph; left; split=> //; exact/real_total_integrand_graph.
  rewrite lee_fin /phi /= menne_tilt_weightE -[leRHS]mul1r.
  exact (@ler_wpM2r R (mdist T z.2) (mdist_ge0 T z.2) (f (fs z)) 1 (andP (unit_f (fs z))).2).
- exists 0%E, 0%E; split.
    by apply/partial_function_zero_extension_graph; right.
  by split; first by apply/partial_function_zero_extension_graph; right.
Qed.

End MultilayerTranslatedTilt.
