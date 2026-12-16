(** OpenAI (2026), Lemma 2.3(3), blueprint lt:jacobian.
    Decompose the open set into disjoint Borel sets with compact
    closure inside it. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope ereal_scope.

Section AreaPartition.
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

(** Source for [aer_area_partition]: blueprint lt:jacobian,
    item:lt:jac:count. Disjointify the open cover supplied by
    Allard (1972), 2.6(2), p. 424. *)
Lemma aer_area_partition : open U ->
  exists B K : nat -> set X,
    [ /\ forall j, compact (K j) /\ K j `<=` U,
      forall j, borel_set (B j) /\ B j `<=` interior (K j),
      forall i j, i != j -> forall x, B i x -> B j x -> False &
      (\bigcup_j B j)%classic = U ].
Proof.
move=> op.
have [K [O [keys pieces _ cover]]] := open_set_compact_exhaustion op.
exists (set_sequence_disjointify O), K; split=> //.
- move=> j; split.
  + apply: borel_set_difference; first exact: open_borel_set (pieces j).1.
    apply: borel_set_countable_union; first exact: countableP.
    by move=> i _; exact: open_borel_set (pieces i).1.
  move=> x [ox _].
  exact: (filterS (pieces j).2 (open_nbhs_nbhs (conj (pieces j).1 ox))).
- exact: set_sequence_disjointify_disjoint.
rewrite set_sequence_disjointify_union; apply/seteqP; split=> // x [j _ ox].
exact: ((keys j).2 _ ((pieces j).2 _ ox)).
Qed.

Hypothesis var : allard_local_varifold V.

(** Source for [aer_bundle_borel_integrand]: blueprint lt:jacobian,
    eq:lt:jac:representation. Use the inclusion of the Grassmann
    bundle over U into the full bundle. *)
Lemma aer_bundle_borel_integrand (w : GB -> extended_real_line R) :
  is_borel_function w -> is_measure_measurable_function V
    (partial_function_precompose inc (partial_function_total w)).
Proof.
move=> bw.
have incl : continuous inc := @metric_subset_inclusion_continuous R GB (pt @^-1` U).
apply: (@measurable_function_graph_equivalent R L _ _ (partial_function_total (w \o inc))).
  by [].
exact: (borel_map_measure_measurable var.1 (radon_borel_regular var.1 var.2)
  (borel_function_composition (continuous_borel_function incl) bw)).
Qed.

(** Source for [aer_cut_borel_integrand]: blueprint lt:jacobian,
    eq:lt:jac:representation on one part of the exhaustion. *)
Lemma aer_cut_borel_integrand (C : set X) (w : GB -> extended_real_line R) :
  is_borel_function w -> is_measure_measurable_function (cut C) (partial_function_total w).
Proof.
move=> bw; apply: pushforward_function_measurable_from_composition.
exact: (measurable_function_for_restricted_measure var.1 _ (aer_bundle_borel_integrand bw)).
Qed.

(** Source for [aer_bundle_partition_sum]: blueprint lt:jacobian,
    item:lt:jac:count. Countable additivity on the inverse images
    holds also after intersection with an arbitrary test set. *)
Theorem aer_bundle_partition_sum (B : nat -> set X) :
  (forall j, borel_set (B j)) ->
  (forall i j, i != j -> forall x, B i x -> B j x -> False) ->
  (\bigcup_j B j)%classic = U ->
  forall Z, W Z = nonnegative_sum [set: nat] (fun j => cut (B j) Z).
Proof.
move=> borel disjoint cover Z.
pose P : L -> X := pt \o inc.
have incl : continuous inc := @metric_subset_inclusion_continuous R GB (pt @^-1` U).
have pc : is_borel_function P :=
  borel_function_composition (continuous_borel_function incl)
    (continuous_borel_function (@grassmann_bundle_point_continuous R n m)).
pose F j := P @^-1` (B j).
have meas j : measure_measurable V (F j).
  exact: (borel_regular_borel_measurable var.1 (radon_borel_regular var.1 var.2)
    (borel_function_preimage pc (borel j))).
have all : (\bigcup_j F j)%classic = setT.
  apply/seteqP; split; first exact: subsetT.
  move=> z _; have in_U : U (P z) := set_valP z.
  by rewrite -cover in in_U; have [i _ hi] := in_U; exists i.
have apart i j (ne : i != j) x : F i x -> F j x -> False := disjoint i j ne (P x).
have sum := measure_disjoint_union_intersection_sum var.1 meas apart (inc @^-1` Z).
by rewrite all setTI in sum.
Qed.
(** Source for [aer_fibre_partition_sum]: blueprint lt:jacobian,
    item:lt:jac:count. Sum first over the disjoint pieces of the
    open set, then over the sheets. Counting measure gives the
    formula even for an infinite fibre. *)
Theorem aer_fibre_partition_sum (p : X -> X) (A B : nat -> set X) (c : nat -> nat) y :
  (forall i, A i `<=` U) ->
  (forall i j, i != j -> forall x, B i x -> B j x -> False) ->
  (\bigcup_j B j)%classic = U ->
  @aer_fibre_count R X X p A c y =
    nonnegative_sum [set: nat] (fun j =>
      @aer_fibre_count R X X p (fun i => A i `&` B j) c y).
Proof.
move=> inside apart cover.
pose f (D : set X) := partial_function_source_restrict D (partial_function_total p).
pose C (D : set X) := @partial_mapping_multiplicity R _ _ (f D) y.
have nonneg D : 0 <= C D := partial_mapping_multiplicity_nonnegative _ _ _.
have piece i : C (A i) = nonnegative_sum [set: nat] (fun j => C (A i `&` B j)).
  pose S := partial_mapping_fibre (f (A i)) y.
  have cut : U `&` S = S.
    apply/seteqP; split=> [x [_ h] //|x h]; split=> //.
    exact: (inside i x h.1).
  have sum := @measure_disjoint_union_intersection_sum R X (@counting_measure R X) B
    (@counting_measure_is_measure R X) (fun j => @counting_measure_measurable R X (B j))
    apart S.
  rewrite cover cut in sum; rewrite /C /partial_mapping_multiplicity -/S sum.
  apply: nonnegative_sum_ext=> j _; congr (counting_measure _).
  by apply/seteqP; split=> [x [b [a v]]|x [[a b] v]]; split=> //; split.
pose term (ij : nat*nat) :=
  ((c ij.1)%:R : R)%:E * C (A ij.1 `&` B ij.2).
have pos ij : ([set: nat] `*` [set: nat]) ij -> 0 <= term ij.
  move=> _; apply: mule_ge0; [by rewrite lee_fin ler0n | exact: nonneg].
rewrite -(@nonnegative_sum_product_second R (Choice.clone nat _) (Choice.clone nat _)
  setT setT term pos) (nonnegative_sum_product_first pos).
apply: nonnegative_sum_ext=> i _.
change (((c i)%:R : R)%:E * C (A i) = nonnegative_sum setT (fun j => term (i,j))).
by rewrite piece /term /= nonnegative_sum_extended_scale //.
Qed.
End AreaPartition.
