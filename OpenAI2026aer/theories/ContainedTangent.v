(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    Identification of the plane of a rectifiable varifold on a surface. *)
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
  AllardLocalVarifoldRestriction AllardLocalIntegralCut AllardCompactnessStatement
  AllardFiniteTangentProjector AllardLocalWeightRegularity AllardRectifiableSeries
  AllardBesicovitchMeasures AllardLocalVarifoldOpenRestriction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContainedTangent.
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
Variable S : set X.
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Hypothesis surface : @is_euclidean_submanifold R n m 2 S.

(** Source for [aer_contained_plane]: blueprint ce:constancy,
    first paragraph. Apply Federer (1969), 3.2.16, p. 252, to S.
    The two planes have the same dimension. *)
Lemma aer_contained_plane (rho : set X -> \bar R) (x : X) (T : G) :
  is_measure rho -> rho (~` S) = 0%E -> S x ->
  partial_function_graph (tangent rho) x T -> (set_val T : Hom E E) = tau x.
Proof.
move=> mr null sx /approximate_tangent_planeE plane.
have zero := @metric_restricted_density_zero_empty R (real_norm_metric_space GN) m rho x mr.
have same : measure_restrict rho set0 = measure_restrict rho (~` S).
  apply: funext=> B; rewrite /measure_restrict set0I (measure_empty mr).
  by rewrite (measure_null_subset mr (@subIsetl X (~` S) B) null).
rewrite same in zero.
have [_ [W [eqn proj]]] :=
  @allard_finite_tangent_projector_specification R n m S 2%N x isT surface sx.
have included v : grassmann_val (projector_subspace R n m T) v -> grassmann_val W v.
  move=> /projector_subspaceE hv; rewrite -eqn.
  have direction : measure_approximate_tangent_cone GN rho m x v by rewrite plane.
  exact: (direction S zero).
have equal : projector_subspace R n m T = W.
  by apply: grassmann_ext; exact: grassmann_equal_dimension_inclusion included.
rewrite -(subspace_projectorK T) subspace_projectorE equal.
exact: (grassmann_projection_unique hB (grassmann_projectionP _ _ _ _) proj).
Qed.
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation T := (fun z : L => (set_val (inc z).2 : Hom E E)).
Variable V : set L -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation cut := (@allard_local_base_cut R n m U V).
Hypotheses (mn : (m <= n)%N) (ou : open U) (integral : is_local_integral_varifold V).

(** Source for [aer_contained_cut]: blueprint ce:constancy,
    first paragraph. Apply Allard (1972), 3.5(1)(b), p. 432, to
    the restriction of the varifold over a compact set. *)
Lemma aer_contained_cut (C : set X) :
  compact C -> C `<=` U -> C `&` measure_support mu `<=` S ->
  measure_almost_everywhere_on V (pos @^-1` C) [set z |
    S (pos z) /\ T z = tau (pos z)].
Proof.
move=> cc cu sub.
have iv := allard_local_integral_cut ou cc cu integral.
have [t [_ on_plane graph]] := allard_3_5_1_b_pushforward mn (integral_varifold_rectifiable iv).
have mr := (allard_3_1 iv.1).1.
have mm := allard_local_weight_is_measure integral.1.
have null : varifold_weight (cut C) (~` S) = 0%E.
  rewrite allard_local_base_cut_weight.
  apply: (measure_null_subset mm _ (allard_support_complement_null mm)).
  by move=> x [ns cx] sx; apply: ns; exact: sub.
pose good := [set z : GB | S (pt z) /\ (set_val z.2 : Hom E E) = tau (pt z)].
have empty : cut C (~` good) = 0%E.
  rewrite graph /measure_pushforward.
  apply: (measure_null_subset mr _ (measure_null_union mr null on_plane))=> x bad.
  apply: contrapT=> out.
  have sx : S x by apply: contrapT=> ns; apply: out; left.
  have [P [hx he]] : partial_function_agreement (tangent (varifold_weight (cut C)))
      (partial_function_total t) x by apply: contrapT=> nx; apply: out; right.
  apply: bad; split=> //=.
  by rewrite he; exact: (aer_contained_plane mr null sx hx).
exact empty.
Qed.
(** Source for [aer_contained_tangent]: blueprint ce:constancy,
    first paragraph. Exhaust W by compact subsets. *)
Theorem aer_contained_tangent (W : set X) :
  open W -> W `<=` U -> W `&` measure_support mu `<=` S ->
  measure_almost_everywhere_on V (pos @^-1` W) [set z |
    S (pos z) /\ T z = tau (pos z)].
Proof.
move=> ow wu sub.
have [K [O [keys pieces _ cover]]] := @open_set_compact_exhaustion R n W ow.
pose good := [set z : L | S (pos z) /\ T z = tau (pos z)].
have null i : V (pos @^-1` (K i) `\` good) = 0%E.
  have [ck kw] := keys i.
  apply: (aer_contained_cut ck (subset_trans kw wu)).
  by move=> x [kx sx]; apply: sub; split=> //; exact: kw.
have mv := integral.1.1.
apply: (measure_null_subset mv _
  (measure_null_countable_union mv (countableP [set: nat]) (fun i _ => null i))).
move=> z [wz fail]; have [i _ oz] := cover (pos z) wz.
by exists i=> //; split=> //; exact: (pieces i).2.
Qed.
End ContainedTangent.
