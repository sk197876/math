(** OpenAI (2026), Lemma 2.3(3), blueprint lt:jacobian.
    Area formula with the count over positive integer densities. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP NormRegularity NormMetric
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction PartialFunctionPrecomposition
  HausdorffMeasure HausdorffClosedCoverAgreement MeasureUP MeasureIntegralUP ExtendedRealOrderTopology MeasureRestriction
  BorelFunctionUP BorelFunctionBasic TopologicalBorel MetricSubsetBackground
  MeasureBasic MeasurePushforward MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  MeasureNullModification MeasureSupportUP MeasureSupport MeasureSupportLaws RadonSupport
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP NonnegativeSum NonnegativeSumSupport
  MeasureApproximateTangentUP MeasureApproximateJacobian EuclideanLinearJacobian
  MetricDensities RectifiableSetUP MeasureRectifiableSubset EuclideanDistributionMeasureContext
  AdmissibleDeformationRectifiableLocal ClassOneDomainNullImage.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardRectifiableVarifolds
  AllardSetVarifold AllardRectifiableSum AllardRectifiableSeries AllardRectifiableDensity
  AllardRectifiableTangent AllardIntegralDensity AllardLocalVarifoldRestriction
  AllardLocalIntegralCut AllardCompactnessStatement AllardLocalIntegralDensity
  AllardLocalVarifoldOpenRestriction AllardRadialSmoothLocalisation AllardImageVarifoldMaps.
From OpenAI2026aer Require Import CarrierArea LocalArea FibreCount SheetDensity SheetCriticalImage DensityCount CountAgreement.
From Federer Require Import MeasurableAlmostModification MeasurableFunctionUP MeasureIntegralAlmostEquality
  MeasureIntegralGraphEquivalence MeasureSubsetIntegral PartialZeroExtension SubmanifoldBorel
  EuclideanSubmanifoldUP BorelFamilyBasic RestrictedFunctionMeasurability.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import NearestTube TubeArea BorelJacobian CountIntegral
  FiniteCount ProjectionMass.
From Federer Require Import NonnegativeSumRestriction.
From mathcomp Require Import finmap.
From Federer Require Import NonnegativeSumCountable.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section DensityArea.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation H := (@hausdorff_measure R X m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation tangent := (@approximate_tangent_plane R n m).
Local Notation density := (@metric_density R X m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation cut := (@allard_local_base_cut R n m U V).
Variables (A : nat -> set X) (c : nat -> nat).
Local Notation k := (fun i => ((c i)%:R : R)).
Local Notation th := (@rectifiable_sum_density R n (fun i => (c i)%:R) A).
Hypotheses (op : open U) (var : allard_local_varifold V) (sheets : aer_sheets V A c).
Variables (p : X -> X) (D : X -> Hom E E).
Hypothesis smooth : is_norm_class_one_field N N U p D.
Local Notation J x T := (euclidean_linear_jacobian m (hom_comp (D x)
  (set_val (T : G) : Hom E E))).
Local Notation W := (@aer_counted_points R n m U V D).
Local Notation d := (@upper_metric_density R X m mu).
Local Notation count := (@aer_density_count R n m U V p D).
Local Notation series := (@aer_fibre_count R X X p A c).
Local Notation mh := (@hausdorff_measure_is_measure R X m).
Local Notation line := (extended_real_line R).
Local Notation proj z := (p (pt (inc z))).
Local Notation jac z := (image_bundle_jacobian D (inc z)).
Hypothesis mn : (m <= n)%N.

(** Source for [aer_density_count_measurable]: blueprint lt:jacobian,
    item:lt:jac:count. Use completeness of Hausdorff measure. *)
Lemma aer_density_count_measurable :
  is_measure_measurable_function H (partial_function_total (fun y => (count y : line))).
Proof.
have meas := @aer_count_measurable R n m U V var p D op smooth A c mn sheets.
apply: (measurable_function_almost_equal mh meas).
apply: (measure_almost_everywhere_mono mh _ (aer_count_agreement op var sheets smooth)).
by move=> y /= eqn; exists (series y); split=> //=.
Qed.

(** Source for [aer_density_count_outside]: blueprint lt:jacobian,
    item:lt:jac:count. The count vanishes off the image of U. *)
Lemma aer_density_count_outside y : ~ (p @` U) y -> count y = 0.
Proof.
move=> out; apply: nonnegative_sum_zero=> x [xy [ux _]].
by exfalso; apply: out; exists x.
Qed.

(** Source for [aer_density_area]: blueprint lt:jacobian,
    item:lt:jac:count. Multiplication by a nonnegative function
    preserves the almost everywhere equality, also at infinity. *)
Theorem aer_density_area (g : X -> line) :
  is_borel_function g -> (forall y, 0 <= g y) ->
  exists a, is_measure_integral V (partial_function_total
    (fun z : L => (g (proj z) * (jac z)%:E : line))) a /\
    is_measure_integral H (partial_function_total
      (fun y => (g y * count y : line))) a.
Proof.
move=> bg g0.
have [a [source target]] := @aer_area_formula R n m U V p D smooth op g bg g0 A c mn var sheets.
exists a; split=> //; apply: (measure_integral_almost_equal mh target).
apply: (measure_almost_everywhere_mono mh _ (aer_count_agreement op var sheets smooth)).
by move=> y /= eqn; exists (g y * series y); split=> //=; rewrite eqn.
Qed.
(** Source for [aer_density_base_area]: blueprint lt:jacobian,
    item:lt:jac:count. Represent a Borel function on S by a function
    on the ambient space with unrestricted values off S. *)
Theorem aer_density_base_area (S : set X) (g : X -> line) :
  borel_set S -> (forall x, U x -> S (p x)) ->
  (forall O, open O -> borel_set (S `&` (g @^-1` O))) ->
  (forall y, S y -> 0 <= g y) ->
  exists a, is_measure_integral V (partial_function_total
    (fun z : L => (g (proj z) * (jac z)%:E : line))) a /\
    is_measure_subset_integral H S (partial_function_total
      (fun y => (g y * count y : line))) a.
Proof.
move=> bs maps relative g0.
pose h (y : X) := if pselect (S y) then g y else (0 : line).
have on y (sy : S y) : h y = g y by rewrite /h; case: pselect.
have off y (sy : ~ S y) : h y = 0 by rewrite /h; case: pselect.
have h0 y : 0 <= h y by rewrite /h; case: pselect=> //; exact: g0.
have bh : is_borel_function h.
  move=> O oo; have pre := relative O oo.
  case: (pselect (O 0))=> o0.
  - have eqn : h @^-1` O = (S `&` (g @^-1` O)) `|` (~` S).
      apply/seteqP; split=> y.
      + rewrite /preimage /h /=; case: pselect=> sy oy; [by left|by right].
      by move=> [[sy oy]|sy]; rewrite /preimage /=; [rewrite (on _ sy)|rewrite (off _ sy)].
    rewrite eqn; exact (borel_family_binary_union (borel_sets_family X)
      pre (borel_set_complement bs)).
  have eqn : h @^-1` O = S `&` (g @^-1` O).
    apply/seteqP; split=> y.
    - rewrite /preimage /h /=; case: pselect=> sy oy; first by split.
      exfalso; exact: (o0 oy).
    by move=> [sy oy]; rewrite /preimage /= (on _ sy).
  by rewrite eqn.
have [a [source target]] := aer_density_area bh h0.
exists a; split.
- move: source; congr (is_measure_integral _ (partial_function_total _) _).
  by apply: funext=> z; rewrite (on _ (maps _ (set_valP z))).
apply: (@measure_integral_graph_equivalent R X H _ _ a _ target)=> y v.
case: (pselect (S y))=> sy.
- by rewrite partial_function_zero_extension_on //= (on _ sy).
by rewrite partial_function_zero_extension_off //= (off _ sy) mul0e.
Qed.
End DensityArea.
