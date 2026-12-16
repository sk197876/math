(** OpenAI (2026), Lemma 5.1. Tangent planes in the local bundle. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormMetric TangentConeUP EuclideanSubmanifoldUP
  ModuleQuotient GrassmannSubspaces GrassmannHomogeneousSpace GrassmannDimensionInclusion FiniteCoordinates
  PartialFunctionUP PartialFunctionBasic MetricDensities MetricDensityZeroUnions
  MeasureApproximateTangentUP MeasureUP MeasureBasic MeasureRestriction MeasurePushforward
  MeasureNullModification MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  BorelFunctionUP MetricSubsetBackground MeasureSupport MeasureSupportLaws RadonSupport.
From Allard Require Import AllardGrassmann AllardGrassmannSubspaces AllardVarifolds AllardLocalVarifolds
  AllardRectifiableVarifolds AllardSetVarifold AllardRectifiableStructure AllardIntegralDensity
  AllardLocalVarifoldRestriction AllardLocalIntegralDensity AllardLocalIntegralCut AllardCompactnessStatement
  AllardFiniteTangentProjector AllardLocalWeightRegularity AllardRectifiableSeries
  AllardBesicovitchMeasures AllardLocalVarifoldOpenRestriction.
From Federer Require Import LipschitzUP HausdorffMeasure HausdorffRestrictedLipschitz.
From Allard Require Import AllardLocalFirstVariation.
From OpenAI2026aer Require Import TypicalPoints CompactSupportWeight ProjectionMass.
From Federer Require Import EuclideanDistributionMeasureContext MetricDensityZeroPowerMass.
From mathcomp Require Import lra ring.
From Federer Require Import MeasureSplit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExcessCarrier.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation tangent := (@approximate_tangent_plane R n m).

Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation cut := (@allard_local_base_cut R n m U V).
Local Notation variation := (@allard_local_total_first_variation R n m U V).
Local Notation H := (@hausdorff_measure R X m).
Hypotheses (mn : (m <= n)%N) (ou : open U) (integral : is_local_integral_varifold V).
Variable K : set X.
Hypotheses (ck : compact K) (ku : K `<=` U).


Local Notation XN := (real_norm_metric_space GN).

Local Lemma restrict_tangent (a : X) (T : G) (C : set X) :
    interior C a -> partial_function_graph (tangent (varifold_weight (cut C))) a T ->
    partial_function_graph (tangent mu) a T.
Proof.
move=> inside /approximate_tangent_planeE tcone.
apply/approximate_tangent_planeE; rewrite -tcone.
have open_C : @open XN (interior C).
  exact: (@open_comp XN X id (interior C)
    (fun x _ => @euclidean_distribution_norm_to_inner R n x) (open_interior C)).
have same S := @allard_density_local_agreement R XN m
  (measure_restrict (varifold_weight (cut C)) (~` S)) (measure_restrict mu (~` S))
  (interior C) a open_C inside
  (fun A sub => @local_varifold_weight_base_cut R n m U V C ((~` S) `&` A)
    (subset_trans (@subIsetr X (~` S) A) (subset_trans sub (@interior_subset X C)))) 0%E.
apply/seteqP; split=> v hv S hS; apply: hv.
- exact: (same S).1 hS.
exact: (same S).2 hS.
Qed.

(** Source for [aer_excess_carrier]: blueprint ex:bottom.
    Use Allard 3.5(1)(b) on a compact enlargement and
    recover the original tangent at all interior points. *)
Theorem aer_excess_carrier :
    measure_almost_everywhere_on V (pos @^-1` K)
      [set z : L | partial_function_graph (tangent mu) (pos z) (inc z).2].
Proof.
have [C [O [cc cu oo oc ko]]] := aer_compact_interior ou ck ku.
have iv := allard_local_integral_cut ou cc cu integral.
have [t [_ on_plane graph]] := allard_3_5_1_b_pushforward mn (integral_varifold_rectifiable iv).
have mr := (allard_3_1 iv.1).1.
pose bad := [set z : GB | K (pt z) /\ ~ partial_function_graph (tangent mu) (pt z) z.2].
have null : cut C bad = 0%E.
  rewrite graph /measure_pushforward.
  apply: (measure_null_subset mr _ on_plane)=> x [kx out] [P [hx he]].
  have inside : interior C x.
    exact (filterS oc (open_nbhs_nbhs (conj oo (ko _ kx)))).
  apply: out; change (t x = P) in he.
  change (partial_function_graph (tangent mu) x (t x)).
  by rewrite he; exact (restrict_tangent inside hx).
have sub : bad `<=` pt @^-1` C by move=> z [kz _]; exact (oc _ (ko _ kz)).
rewrite (allard_local_base_cut_agreement V sub) in null.
exact null.
Qed.

Variables (p : X -> X) (B : set X).
Hypothesis covers : (U `&` measure_support mu) `&` (p @^-1` B) `<=` K.

(** Source for [aer_excess_preimage]: blueprint ex:bottom.
    Restrict the positions to the support of the local
    weight over the chosen patch. *)
Lemma aer_excess_preimage :
    measure_almost_everywhere V [set z : L | B (p (pos z)) ->
      [ /\ K (pos z), measure_support mu (pos z) &
        partial_function_graph (tangent mu) (pos z) (inc z).2] ].
Proof.
have both := measure_almost_everywhere_and integral.1.1
  (radon_support_complement_null integral.1.1 integral.1.2)
  ((measure_almost_everywhere_on_implication _ _ _).1 aer_excess_carrier).
apply: (measure_almost_everywhere_mono integral.1.1 _ both)=> z [sz tangent_z] bz.
have supp := aer_bundle_support integral.1 sz.
have kz := @covers _ (conj supp bz).
split; [exact kz|exact supp.2|exact (tangent_z kz)].
Qed.
End ExcessCarrier.
