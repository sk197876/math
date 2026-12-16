(** OpenAI (2026), Lemma 2.3(3), blueprint lt:jacobian.
    Area formula for an integral varifold in an open set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction PartialMappingMultiplicity
  HausdorffMeasure MeasureRestriction MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP ExtendedRealOrderTopology CoveringFamilyUP LipschitzUP BorelFunctionUP
  BorelFunctionBasic MeasurableGraphEquivalence PartialFunctionPrecomposition
  MeasurableFunctionUP RectifiableSetUP MeasureRectifiableSubset
  BVCurveMeasurable NonnegativeSum NonnegativeSumExtendedScale NonnegativeSumSupport
  RadonBorelRegularity RadonMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds.
From Federer Require Import SetSequenceDisjointification MeasureSequencePrefixes
  MeasureDisjointIntersectionSum MeasurePushforward PushforwardMeasurableFunctions
  BorelRegularMeasureUP TopologicalBorel MetricSubsetBackground
  MeasureFiniteClosure MeasureCountableClosure MeasureIntegralBounds.
From Allard Require Import AllardLocalVarifoldOpenRestriction.
From Federer Require Import HausdorffClosedCoverAgreement RestrictedFunctionMeasurability
  NonnegativeSumProduct CountingMeasure.
From OpenAI2026aer Require Import FibreCount.

From Federer Require Import EuclideanLinearJacobian InnerClassOneCompactLipschitz
  PushforwardIntegral TotalNonnegativeSeriesIntegral.
From Allard Require Import AllardRectifiableVarifolds AllardSetVarifold AllardCompactnessStatement
  AllardLocalIntegralCut AllardRectifiableSeriesIntegral.
From OpenAI2026aer Require Import SeriesArea AreaPartition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section LocalArea.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation H := (@hausdorff_measure R X m).
Local Notation N := (inner_norm hB).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation cut := (@allard_local_base_cut R n m U V).
Local Notation W := (@allard_local_to_ambient R n m U V).
Variables (A : nat -> set X) (c : nat -> nat).
Local Notation S i := (@set_varifold R n m (A i)).

(** Source for [aer_sheets]: Allard (1972), 3.5, p. 431,
    as in the definition of a local integral varifold. Fix the
    representation so that all tests use the same fibre count. *)
Record aer_sheets : Prop := {
  aer_coefficients_positive : forall i, (0 < c i)%N;
  aer_sheets_inside : forall i, A i `<=` U;
  aer_sheets_measurable : forall i, measure_measurable H (A i);
  aer_sheets_rectifiable : forall i K, compact K -> K `<=` U ->
    is_measure_m_rectifiable H m (A i `&` K);
  aer_sheets_series : forall Z, V Z = nonnegative_sum [set: nat]
    (fun i => (c i)%:R%:E * S i (inc @` Z))
}.

Variables (p : X -> X) (D : X -> Hom E E).
Local Notation J x T := (euclidean_linear_jacobian m (hom_comp (D x) (set_val (T : G) : Hom E E))).
Local Notation count := (@aer_fibre_count R X X p A c).
Hypotheses (mn : (m <= n)%N) (op : open U)
  (var : allard_local_varifold V)
  (sheets : aer_sheets)
  (smooth : is_norm_class_one_field N N U p D).
Variables (g : X -> \bar R) (w : GB -> extended_real_line R).
Hypotheses (bw : is_borel_function w)
  (w0 : forall z, 0 <= w z) (g0 : forall y, 0 <= g y)
  (formula : forall x T, U x -> w (x,T) = g (p x) * (J x T)%:E).

(** Source for [aer_area_on_piece]: blueprint lt:jacobian,
    eq:lt:jac:area. A piece B lies in the interior of a compact
    subset K of U. No smoothness of the boundary of B is needed. *)
Lemma aer_area_on_piece (B K : set X) :
  compact K -> K `<=` U -> borel_set B -> B `<=` interior K ->
  exists a, is_measure_integral (cut B) (partial_function_total w) a /\
    is_measure_integral H (partial_function_total (fun y =>
      (g y * @aer_fibre_count R X X p (fun i => A i `&` B) c y : extended_real_line R))) a.
Proof.
move=> compactK inside borel part.
have mb := borel_regular_borel_measurable (@hausdorff_measure_is_measure R X m)
  (@hausdorff_measure_borel_regular R X m) borel.
have [rect meas series] := @allard_local_base_cut_integral_series R n m U V B K c A
  compactK inside part mb (aer_sheets_inside sheets) (aer_sheets_measurable sheets)
    (aer_sheets_rectifiable sheets) (aer_sheets_series sheets).
have cm : is_measure (cut B) :=
  measure_pushforward_is_measure inc (measure_restrict_is_measure var.1 _).
have diff x : U x -> has_norm_differential N N U p x (D x).
  move=> ux; exact (norm_class_one_differential smooth ux).
have incl i : A i `&` B `<=` U by move=> x [ax _]; exact (@aer_sheets_inside sheets i x ax).
have [M [M0 [Mge lip]]] := @inner_class_one_compact_lipschitz R E E _ _ hB hB
  U K p (ex_intro _ D smooth) inside compactK.
have each i : is_metric_lipschitz (A i `&` B) p.
  exists M; split=> //; split=> // x y [_ bx] [_ by'].
  exact (@lip x y (interior_subset (part x bx)) (interior_subset (part y by'))).
exact (@SeriesArea.aer_series_area R n m U p D (cut B) (fun i => A i `&` B) c g w mn cm
  (aer_cut_borel_integrand var B bw) incl rect meas series diff each bw w0 g0
  (fun i x T ax => @formula x T (@incl i x ax))).
Qed.
(** Source for [aer_local_area]: blueprint lt:jacobian,
    item:lt:jac:count. Both integrals are sums of the same
    nonnegative series. The test on the source is restricted to
    the Grassmann bundle over the open set U. *)
Theorem aer_local_area :
  exists a, is_measure_integral V (partial_function_precompose inc (partial_function_total w)) a /\
    is_measure_integral H (partial_function_total
      (fun y => (g y * count y : extended_real_line R))) a.
Proof.
have [B [K [keys pieces apart cover]]] := aer_area_partition op.
pose C j := @aer_fibre_count R X X p (fun i => A i `&` B j) c.
have [a integral] := choice (fun j => @aer_area_on_piece (B j) (K j)
  (keys j).1 (keys j).2 (pieces j).1 (pieces j).2).
have pos j y : 0 <= C j y := aer_fibre_count_nonnegative _ _ _ _ _.
have eqn : (fun y => (g y * count y : extended_real_line R)) =
    (fun y => nonnegative_sum [set: nat] (fun j => g y * C j y)).
  apply: funext=> y.
  rewrite (@aer_fibre_partition_sum R n U p A B c y (aer_sheets_inside sheets) apart cover).
  by rewrite nonnegative_sum_extended_scale.
exists (nonnegative_sum [set: nat] a); split; last first.
  rewrite eqn.
  apply: (@total_nonnegative_series_integral R X H (@hausdorff_measure_is_measure R X m)
    (fun j y => (g y*C j y : extended_real_line R))).
  - by move=> j y; exact: mule_ge0 (g0 y) (pos j y).
  by move=> j; exact: (integral j).2.
have mw := aer_bundle_borel_integrand var bw.
apply: (@measure_pushforward_integral_iff R L GB V var.1 inc
  (partial_function_total w) mw _).2.
have all := @aer_bundle_partition_sum R n m U V var B (fun j => (pieces j).1) apart cover.
have sum Z : W Z = nonnegative_sum [set: nat] (fun j => (1:R)%:E * cut (B j) Z).
  by rewrite all; apply: nonnegative_sum_ext=> j _; rewrite mul1e.
have one : nonnegative_sum [set: nat] a =
    nonnegative_sum [set: nat] (fun j => (1:R)%:E * a j).
  by apply: nonnegative_sum_ext=> j _; rewrite mul1e.
rewrite one.
apply: (@allard_rectifiable_series_integral R GB W (fun j => cut (B j))
  (fun _ => 1%R) w a (measure_pushforward_is_measure inc var.1) _ _ sum _ w0).
- move=> j; exact: (measure_pushforward_is_measure inc (measure_restrict_is_measure var.1 _)).
- by move=> j; exact: ler01.
- exact: (pushforward_function_measurable_from_composition mw).
by move=> j; exact: (integral j).1.
Qed.
End LocalArea.
