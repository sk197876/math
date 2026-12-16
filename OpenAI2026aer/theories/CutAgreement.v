(** OpenAI (2026), Lemma 2.7. Agreement of the two counts
    for arbitrary restrictions in the source. *)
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
From OpenAI2026aer Require Import CarrierArea LocalArea FibreCount SheetDensity SheetCriticalImage DensityCount.
From Federer Require Import NonnegativeSumRestriction.
From mathcomp Require Import finmap.
From Federer Require Import NonnegativeSumCountable.
From OpenAI2026aer Require Import CountAgreement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section CutAgreement.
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
Local Notation mh := (@hausdorff_measure_is_measure R X m).
Local Notation restricted B y :=
  (nonnegative_sum ([set x | p x = y] `&` (W `&` B)) d).
Local Notation sheets_in B :=
  (@aer_fibre_count R X X p (fun i => A i `&` B) c).

(** Source for [aer_cut_agreement]: blueprint lt:jacobian,
    eq:lt:jac:area and lt:config. Remove the same null image
    for all restrictions of the fibre. *)
Theorem aer_cut_agreement :
  measure_almost_everywhere H [set y | forall B : set X,
    restricted B y = sheets_in B y].
Proof.
have ae := aer_sheet_density op var sheets.
pose bad := U `\` [set x | partial_function_graph (density mu) x (th x)].
have first := @class_one_domain_hausdorff_null_image R n n m U bad p
  (ex_intro _ D smooth) (fun x hx => hx.1) ae.
have others := measure_null_countable_union mh (countableP [set: nat])
  (fun i _ => aer_sheet_exceptional_image op var sheets smooth i).
apply: (measure_null_subset mh _ (measure_null_union mh first others)).
move=> y fail; apply: contrapT=> out; apply: fail=> B.
rewrite -nonnegative_sum_restrict aer_fibre_count_points.
apply: nonnegative_sum_ext=> x xy.
case: (boolP (x \in W `&` B))=> [/set_mem [wx bx]|outside].
- have equal : partial_function_graph (density mu) x (th x).
    by apply: contrapT=> err; apply: out; left; exists x=> //; split; first exact wx.1.
  move: equal; rewrite metric_density_graph=> equal.
  rewrite equal.1 /rectifiable_sum_density.
  apply: nonnegative_sum_ext=> i _.
  case: (pselect (A i x))=> ax.
  + by rewrite (asboolT ax) (mem_set (conj ax bx : (A i `&` B) x)).
  rewrite (asboolF ax); case: (boolP (x \in A i `&` B))=> // /set_mem [aix _].
  by case: ax.
rewrite nonnegative_sum_zero // => i _.
case: (boolP (x \in A i `&` B))=> // /set_mem [ax bx].
exfalso; apply: out; right; exists i=> //; exists x=> //.
split=> // wx; by move: outside; rewrite (mem_set (conj wx bx : (W `&` B) x)).
Qed.
End CutAgreement.
