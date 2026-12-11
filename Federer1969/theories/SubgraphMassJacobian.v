(** Federer (1969), 4.5.9 (1), pp. 482 and 486. The graph Jacobian has
    the stated derivative formula almost everywhere. Changing the graph
    outside an open source ball preserves the Jacobian measure inside it. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLocalAgreement InnerNorm GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness FiniteCoordinates LipschitzUP
  EuclideanLebesgueDimensions EuclideanJacobianMeasurable
  ExtendedRealOrderTopology Jacobian JacobianDensityMeasure MeasureUP
  MeasureDensityUP MeasureDensity MeasureSubsetIntegral MeasureAlmostUP
  MeasureAlmostBasic MeasureUpperAlmostEquality PartialFunctionUP
  PartialExtendedOrderLoci PartialZeroExtension
  SubgraphDifferentiableAlmost SubgraphGraphMap SubgraphGraphDifferential
  SubgraphLipschitzModification.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphMassJacobian.
Variable R : realType.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NA := (fun t : R^o => `|t|).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation J h := (extended_euclidean_jacobian (subgraph_graph_map h)).
Local Notation density h :=
  (euclidean_jacobian_measure (subgraph_graph_map h)).

(** Source for [subgraph_extended_jacobian_value]: the calculation of
    the graph Jacobian in Federer 4.5.9 (1), proof on p. 486, expressed
    as a value of the integrand in the measure identity of 3.2.3. *)
Lemma subgraph_extended_jacobian_value (f : Z -> R) x (D : Hom Z R^o) :
  has_norm_differential NZ NA setT f x D ->
  partial_function_graph (J f) x
    (Num.sqrt (1 + \sum_i (D (@coordinate_basis R n i) : R) ^+ 2))%:E.
Proof.
move=> hD.
rewrite /extended_euclidean_jacobian.
eexists; split; last by [].
apply/(euclidean_jacobian_graph n setT (subgraph_graph_map f) x _).
exact: subgraph_graph_jacobian hD.
Qed.

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation ft r := (subgraph_lipschitz_modification f r).

(** Source for [subgraph_jacobian_nonnegative_almost]: the partial
    Jacobian is defined and nonnegative almost everywhere, as needed
    by 2.4.10, p. 85, for Federer 4.5.9 (1), proof on p. 486. *)
Lemma subgraph_jacobian_nonnegative_almost :
  measure_almost_everywhere Leb (partial_extended_nonnegative_locus (J f)).
Proof.
apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R n) _
  (subgraph_differentiable_almost hLip)) => x [D hD].
have hJ := subgraph_extended_jacobian_value hD.
eexists; split; first exact: hJ.
exact: extended_euclidean_jacobian_nonnegative hJ.
Qed.

(** Source for [subgraph_jacobian_measure_is_measure]: as used in the
    mass formula of Federer 4.5.9 (1), proof on p. 486, the Jacobian
    density defines a measure by 2.4.10, p. 85. *)
Lemma subgraph_jacobian_measure_is_measure : is_measure (density f).
Proof.
exact: (measure_with_density_is_measure (euclidean_lebesgue_is_measure R n)
  subgraph_jacobian_nonnegative_almost).
Qed.

(** Source for [subgraph_jacobian_measure_agreement]: the Jacobian
    measure of the modified graph on a source ball is the original
    one, supporting the local use of 3.2.3 in Federer 4.5.9 (1), p. 486.
    The derivatives agree on the open ball by 3.1.1, p. 209, and the
    density ignores the null exceptional set by 2.4.3(2), p. 81. *)
Lemma subgraph_jacobian_measure_agreement (r : R) (A : set Z) :
  (forall x, A x -> NZ x < r) -> density (ft r) A = density f A.
Proof.
move=> hA.
rewrite !(euclidean_jacobian_measure_laws _ _) /measure_subset_upper_integral.
apply: (measure_upper_integral_almost_equal
  (euclidean_lebesgue_is_measure R n)).
apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R n) _
  (subgraph_differentiable_almost hLip)) => x [D hD].
have [hx|hx] := pselect (A x); last first.
  exists (0 : extended_real_line R).
  by rewrite !partial_function_zero_extension_graph; split; right.
have hxr := hA x hx.
have hDt : has_norm_differential NZ NA setT (ft r) x D.
  apply: (@norm_differential_local_agreement R Z R^o NZ NA hNZ
    setT setT f (ft r) x D (r - NZ x)) hD.
  - by rewrite subr_gt0.
  - by [].
  - move=> v hv _; symmetry; apply: subgraph_lipschitz_modification_agree.
    apply: (le_trans (real_seminorm_triangle hNZ.1 _ _)); by lra.
eexists; rewrite !partial_function_zero_extension_graph; split; left;
  split=> //.
  exact: subgraph_extended_jacobian_value hDt.
exact: subgraph_extended_jacobian_value hD.
Qed.

End SubgraphMassJacobian.
