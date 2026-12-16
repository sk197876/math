(** OpenAI (2026), Lemma 2.3(3), blueprint lt:jacobian.
    Summation over the carriers in Allard's definition. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom EuclideanLinearJacobian HilbertFormCompactness NormDifferentialUP NormClassOneUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction PartialMappingMultiplicity
  HausdorffMeasure MeasureRestriction MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP ExtendedRealOrderTopology CoveringFamilyUP LipschitzUP BorelFunctionUP
  MeasurableFunctionUP RectifiableSetUP MeasureRectifiableSubset RectifiableAreaIntegrands
  BVCurveMeasurable NonnegativeSum NonnegativeSumExtendedScale NonnegativeSumSupport.
From Allard Require Import AllardGrassmann AllardRectifiableVarifolds AllardSetVarifold.
From Federer Require Import TotalNonnegativeExtendedScaleIntegral
  TotalNonnegativeSeriesIntegral MeasureNonnegativeIntegral PartialExtendedOrderLoci
  MeasureIntegralUniqueness RadonBorelRegularity RadonMeasureUP.
From Allard Require Import AllardVarifolds AllardLocalVarifolds.
From Allard Require Import AllardRectifiableSeriesIntegral AllardLinearFibreMultiplicity
  AllardLocalIntegralCut AllardCompactnessStatement AllardImageVarifoldMaps.
From OpenAI2026aer Require Import CarrierArea FibreCount.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section SeriesArea.
Variables (R : realType) (X Y : choiceType).
Variables (p : X -> Y) (A : nat -> set X) (c : nat -> nat).
Local Notation f i := (partial_function_source_restrict (A i) (partial_function_total p)).
Local Notation count i y := (@partial_mapping_multiplicity R _ _ (f i) y).
Local Notation N := (@aer_fibre_count R X Y p A c).
Local Notation k i := (((c i)%:R : R)%:E).

(** Source for [aer_count_integral]: blueprint lt:jacobian,
    item:lt:jac:count. Sum the nonnegative integrals of the
    multiplicities, including the values zero and infinity. *)
Lemma aer_count_integral (mu : set Y -> \bar R) (g : Y -> \bar R) (a : nat -> \bar R) :
  is_measure mu -> (forall y, 0 <= g y) ->
  (forall i, is_measure_integral mu (partial_function_total
    (fun y => (g y * count i y : extended_real_line R))) (a i)) ->
  is_measure_integral mu (partial_function_total (fun y => (g y * N y : extended_real_line R)))
    (nonnegative_sum [set: nat] (fun i => k i * a i)).
Proof.
move=> mm g0 integrals.
pose F (i : nat) (y : Y) := (g y * count i y : extended_real_line R).
have pos i y : 0 <= F i y.
  exact: mule_ge0 (g0 y) (partial_mapping_multiplicity_nonnegative _ _ _).
have c0 i : 0 <= k i by rewrite lee_fin ler0n.
have eqn : (fun y => (g y*N y : extended_real_line R)) =
    (fun y => nonnegative_sum [set: nat] (fun i => k i * F i y)).
  apply: funext=> y; rewrite /aer_fibre_count -nonnegative_sum_extended_scale //.
  - by apply: nonnegative_sum_ext=> i _; rewrite /F muleCA.
  move=> i _; apply: mule_ge0 (c0 i) _; exact: partial_mapping_multiplicity_nonnegative.
rewrite eqn.
apply: (@total_nonnegative_series_integral R Y mu mm
  (fun i y => (k i*F i y : extended_real_line R))).
- move=> i y; exact: mule_ge0 (c0 i) (pos i y).
move=> i.
exact: (@total_nonnegative_extended_scale_integral R Y mu mm (F i) (a i) (k i)
  (pos i) (integrals i) (c0 i)).
Qed.
End SeriesArea.
Section CarrierSeries.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation H := (@hausdorff_measure R X m).
Local Notation N := (inner_norm hB).
Variables (U : set X) (p : X -> X) (D : X -> Hom E E).
Local Notation J x T := (euclidean_linear_jacobian m (hom_comp (D x) (set_val (T : G) : Hom E E))).
Variables (V : set GB -> \bar R) (A : nat -> set X) (c : nat -> nat).
Local Notation count := (@aer_fibre_count R X X p A c).
Local Notation S i := (@set_varifold R n m (A i)).

(** Source for [aer_varifold_nonnegative_integral]: blueprint
    lt:jacobian, eq:lt:jac:representation. Use the integral of a
    nonnegative Borel function on the Grassmann bundle. *)
Lemma aer_varifold_nonnegative_integral (V' : set GB -> \bar R) (w : GB -> extended_real_line R) :
  is_varifold V' -> is_borel_function w -> (forall z, 0 <= w z) ->
  exists a, is_measure_integral V' (partial_function_total w) a.
Proof.
move=> [mv rv] bw pos.
have meas := borel_map_measure_measurable mv (radon_borel_regular mv rv) bw.
have ae : measure_almost_everywhere V' (partial_extended_nonnegative_locus (partial_function_total w)).
  apply: (measure_almost_everywhere_mono mv _ (measure_almost_everywhere_true mv)).
  by move=> z _; exists (w z).
esplit.
exact: (nonnegative_measurable_function_integral mv meas ae).1.
Qed.

(** Source for [aer_series_area]: blueprint lt:jacobian,
    item:lt:jac:count. Sum over the sets in the definition of an
    integral varifold in Allard (1972), 3.5, p. 431. Each lies in
    the part of U on which p is Lipschitz. *)
Theorem aer_series_area (g : X -> \bar R) (w : GB -> extended_real_line R) :
  (m <= n)%N -> is_measure V -> is_measure_measurable_function V (partial_function_total w) ->
  (forall i, A i `<=` U) ->
  (forall i, is_measure_m_rectifiable H m (A i)) ->
  (forall i, measure_measurable H (A i)) ->
  (forall B, V B = nonnegative_sum [set: nat] (fun i => (c i)%:R%:E * S i B)) ->
  (forall x, U x -> has_norm_differential N N U p x (D x)) ->
  (forall i, is_metric_lipschitz (A i) p) ->
  is_borel_function w -> (forall z, 0 <= w z) -> (forall y, 0 <= g y) ->
  (forall i x T, A i x -> w (x,T) = g (p x) * (J x T)%:E) ->
  exists a, is_measure_integral V (partial_function_total w) a /\
    is_measure_integral H (partial_function_total (fun y =>
      (g y * count y : extended_real_line R))) a.
Proof.
move=> mn mv mw parts rect meas series diff lip bw w0 g0 formula.
have local_rect i : @is_locally_rectifiable_set R n m (A i).
  split; first exact: meas.
  move=> K _; apply: measure_rectifiable_subset (rect i).
  by move=> x [].
have var_i i := set_varifold_is_varifold (local_rect i).
have each i : exists a, is_measure_integral (S i) (partial_function_total w) a.
  exact: (aer_varifold_nonnegative_integral (var_i i) bw w0).
have [a integral] := choice each.
exists (nonnegative_sum [set: nat] (fun i => (c i)%:R%:E * a i)); split.
- apply: (@allard_rectifiable_series_integral R GB V (fun i => S i)
    (fun i => (c i)%:R) w a mv _ _ series mw w0 integral).
  + by move=> i; exact: varifold_measure (var_i i).
  by move=> i; rewrite ler0n.
apply: (@aer_count_integral R X X p A c H g a (@hausdorff_measure_is_measure R X m) g0).
move=> i.
exact: ((@aer_carrier_area R n m U (A i) p D (parts i) diff g w (a i) mn
  (rect i) (meas i) (lip i) bw (formula i)).1 (integral i)).
Qed.
End CarrierSeries.
