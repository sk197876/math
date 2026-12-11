(** Federer (1969), 4.5.9 (1), pp. 482 and 486. The graph Jacobian is
    the mass of the oriented graph vector and equals the stated square
    root in terms of Df. Projection recovers the source density. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  CurrentCoefficientNorms CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed LipschitzUP EuclideanLebesgueDimensions
  EuclideanJacobianMeasurable JacobianDensityMeasure MeasureAlmostUP
  MeasureAlmostBasic MeasureDensityUP MeasureDensity MeasureDensityTransfer
  MeasurePushforward PartialFunctionUP SummableRealFunctionUP
  NormalTopSlab NormalTopSlabForm SubgraphCurrentBoundary SubgraphGraphMap
  SubgraphDifferentiableAlmost SubgraphGraphOrientation SubgraphMassJacobian
  SubgraphMassFormula SubgraphMassLocal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphMassDerivative.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation VN := (@current_vector_mass R h2 (n + 1) n).
Local Notation p := (@normal_top_projection R n).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation S := (@subgraph_current_boundary R h2 n f).
Local Notation g := (subgraph_graph_map f).
Local Notation rep :=
  (@is_integration_representable_current R h2 (n + 1) n setT hU S).
Local Notation amb hS :=
  (@CurrentOpenAmbientVariation.value R h2 (n + 1) n setT hU S hS).
Local Notation J := (euclidean_jacobian_measure g).
Local Notation j :=
  (real_total_integrand (fun x => VN (subgraph_graph_orientation f x))).

(** Source for [subgraph_graph_jacobian_density]: the density
    (1+|Df|^2)^(1/2) in Federer 4.5.9 (1), p. 482, is the mass of the
    graph vector wherever Df exists, by the calculation on p. 486.
    Equality of measures uses the almost-everywhere law of 2.4.10. *)
Lemma subgraph_graph_jacobian_density : J = measure_with_density Leb j.
Proof.
have hm := euclidean_lebesgue_is_measure R n.
have hEq : measure_almost_equal Leb (extended_euclidean_jacobian g) j.
  apply: (measure_almost_everywhere_mono hm _
    (subgraph_differentiable_almost hLip)) => x [D hD].
  have hJ := subgraph_extended_jacobian_value hD.
  exists (VN (subgraph_graph_orientation f x))%:E; split.
    by rewrite (subgraph_graph_orientation_mass h2 hD).
  exact/real_total_integrand_graph.
apply: funext => A.
exact: (measure_density_unique
  (measure_density_almost_equal hm (euclidean_jacobian_measure_laws g) hEq)
  (measure_with_density_laws Leb j) A).
Qed.

(** Source for [federer_4_5_9_1_mass_derivative]: the variation formula
    in Federer 4.5.9 (1), p. 482, in the derivative form of the printed
    statement. The graph-vector mass used as the density equals the
    printed square root at each point of differentiability. *)
Corollary federer_4_5_9_1_mass_derivative :
  exists hS : rep,
    amb hS = measure_pushforward g (measure_with_density Leb j).
Proof.
have hS := subgraph_graph_variation_representable h2 hLip.
exists hS; rewrite -subgraph_graph_jacobian_density.
exact: (federer_4_5_9_1_mass hLip hS).2.
Qed.

(** Source for [subgraph_graph_projected_variation]: the first equality
    for p_#||S|| following the proof of Federer 4.5.9 (1), p. 486.
    Compose the two measure images and use p o g = 1. *)
Lemma subgraph_graph_projected_variation (hS : rep) :
  measure_pushforward p (amb hS) = J.
Proof.
rewrite (federer_4_5_9_1_mass hLip hS).2.
apply: funext => A; rewrite /measure_pushforward.
congr (J _); apply/seteqP; split=> x.
- change (A (p (g x)) -> A x); by rewrite subgraph_graph_projection.
- change (A x -> A (p (g x))); by rewrite subgraph_graph_projection.
Qed.

End SubgraphMassDerivative.
