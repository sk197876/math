(** OpenAI (2026), Lemma 2.7. Restrict the area formula of
    Lemma 2.3(3) to a Borel subset of the spatial domain. *)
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
From OpenAI2026aer Require Import LocalArea.
From Federer Require Import BorelFamilyBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section CutArea.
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

Variables (p : X -> X) (D : X -> Hom E E).
Local Notation J x T := (euclidean_linear_jacobian m (hom_comp (D x) (set_val (T : G) : Hom E E))).
Local Notation count := (@aer_fibre_count R X X p A c).
Hypotheses (mn : (m <= n)%N) (op : open U)
  (var : allard_local_varifold V)
  (sheets : aer_sheets V A c)
  (smooth : is_norm_class_one_field N N U p D).
Variables (g : X -> \bar R) (w : GB -> extended_real_line R).
Hypotheses (bw : is_borel_function w)
  (w0 : forall z, 0 <= w z) (g0 : forall y, 0 <= g y)
  (formula : forall x T, U x -> w (x,T) = g (p x) * (J x T)%:E).
Variable C : set X.
Local Notation countC := (@aer_fibre_count R X X p (fun i => A i `&` C) c).

(** Source for [aer_cut_bundle_partition]: blueprint lt:jacobian,
    eq:lt:jac:area. Intersect the base restriction with the
    pieces of the compact exhaustion. *)
Lemma aer_cut_bundle_partition (B : nat -> set X) :
  (forall j, borel_set (B j)) ->
  (forall i j, i != j -> forall x, B i x -> B j x -> False) ->
  (\bigcup_j B j)%classic = U ->
  forall Z, cut C Z = nonnegative_sum [set: nat] (fun j => cut (C `&` B j) Z).
Proof.
move=> borel apart cover Z.
have all := aer_bundle_partition_sum var borel apart cover ((pt @^-1` C) `&` Z).
apply: (eq_trans all); apply: nonnegative_sum_ext=> j _.
rewrite /allard_local_base_cut /allard_local_compact_cut /measure_pushforward
  /measure_restrict.
congr (V _); by apply/seteqP; split=> [z [bz [cz hz]]|z [[cz bz] hz]]; split=> //; split.
Qed.
(** Source for [aer_cut_area]: blueprint lt:config,
    eq:lt:multiplier-oscillation. The spatial restriction may
    separate points of the same fibre. *)
Theorem aer_cut_area :
  borel_set C ->
  exists a, is_measure_integral (cut C) (partial_function_total w) a /\
    is_measure_integral H (partial_function_total
      (fun y => (g y * countC y : extended_real_line R))) a.
Proof.
move=> bc.
have [B [K [keys pieces apart cover]]] := aer_area_partition op.
pose P j := C `&` B j.
have bp j := borel_family_binary_intersection (borel_sets_family X) bc (pieces j).1.
have part j : P j `<=` interior (K j) by move=> x [_ bx]; exact ((pieces j).2 x bx).
have [a integral] := choice (fun j => aer_area_on_piece mn var sheets smooth
  bw w0 g0 formula (keys j).1 (keys j).2 (bp j) (part j)).
pose F j := @aer_fibre_count R X X p (fun i => A i `&` P j) c.
have pos j y : 0 <= F j y := aer_fibre_count_nonnegative _ _ _ _ _.
have incl i : A i `&` C `<=` U by move=> x [ax _]; exact (@aer_sheets_inside _ _ _ _ _ _ _ sheets i x ax).
have eqn : (fun y => (g y * countC y : extended_real_line R)) =
    (fun y => nonnegative_sum [set: nat] (fun j => g y * F j y)).
  apply: funext=> y.
  rewrite (aer_fibre_partition_sum p c y incl apart cover).
  rewrite /F /P.
  have e j : (fun i => A i `&` (C `&` B j)) = (fun i => (A i `&` C) `&` B j).
    by apply: funext=> i; rewrite setIA.
  under [RHS]nonnegative_sum_ext do rewrite e.
  by rewrite nonnegative_sum_extended_scale // => j _; exact: aer_fibre_count_nonnegative.
exists (nonnegative_sum [set: nat] a); split; last first.
  rewrite eqn.
  apply: (@total_nonnegative_series_integral R X H (@hausdorff_measure_is_measure R X m)
    (fun j y => (g y*F j y : extended_real_line R))).
  - by move=> j y; exact: mule_ge0 (g0 y) (pos j y).
  by move=> j; exact: (integral j).2.
have all := aer_cut_bundle_partition (fun j => (pieces j).1) apart cover.
have sum Z : cut C Z = nonnegative_sum [set: nat] (fun j => (1:R)%:E * cut (P j) Z).
  by rewrite all; apply: nonnegative_sum_ext=> j _; rewrite mul1e.
have one : nonnegative_sum [set: nat] a =
    nonnegative_sum [set: nat] (fun j => (1:R)%:E * a j).
  by apply: nonnegative_sum_ext=> j _; rewrite mul1e.
rewrite one.
have cm D0 : is_measure (cut D0) :=
  measure_pushforward_is_measure inc (measure_restrict_is_measure var.1 _).
apply: (@allard_rectifiable_series_integral R GB (cut C) (fun j => cut (P j))
  (fun _ => 1%R) w a (cm C) _ _ sum (aer_cut_borel_integrand var C bw) w0).
- exact: (fun j => cm (P j)).
- by move=> j; rewrite ler01.
by move=> j; exact: (integral j).1.
Qed.
End CutArea.
