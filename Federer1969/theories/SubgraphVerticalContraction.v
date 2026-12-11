(** Federer (1969), 4.5.9, p. 487. Evaluating the contraction of S
    by the last coordinate covector amounts to contracting the graph
    orientation by that covector at each point. Naturality identifies
    the contracted graph vector through the differential of f. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  EuclideanBlockLinearMaps FiniteCoordinates ExteriorGrading
  FiniteExteriorPowers ExteriorMaps ExteriorMapScaling
  ExteriorHomogeneousProducts GradedComponents TensorUP AlgebraUP
  AlternatingForms AlternatingPairing AlternatingDual AlternatingProduct
  AlternatingExtension OneFormIdentification OneCovectorInterior
  InteriorNaturality CurrentPositiveInteriorPairing CurrentSpaces
  CurrentContraction CurrentTestFormProduct LipschitzUP
  EuclideanLebesgueDimensions MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP NormalTopSlab NormalTopSlabForm NormalTopForms
  SubgraphCurrentBoundary SubgraphGraphMap SubgraphGraphOrientation
  SubgraphGraphDifferential SubgraphGraphCoordinateForms
  SubgraphGraphLebesgueAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphVerticalContraction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NA := (fun t : R^o => `|t|).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation DT j := (@current_test_space R h2 (n + 1) setT hU j).
Local Notation tv j := (@current_test_value R h2 (n + 1) setT hU j).
Local Notation cv j := (@current_value R h2 (n + 1) setT hU j).
Local Notation last := (@normal_top_last_covector R n).
Local Notation alpha := (@normal_top_last_form R h2 n).
Local Notation con := (@current_contraction R h2 (n + 1) 1 d setT hU alpha).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation iota := (@euclidean_first_injection_map R n 1).
Local Notation DG D := (iota + hom_comp (@subgraph_vertical R n) D).
Local Notation p := (@normal_top_projection R n).

Variable f : Z -> R.
Local Notation S := (@subgraph_current_boundary R h2 n f).
Local Notation g := (subgraph_graph_map f).
Local Notation orient := (subgraph_graph_orientation f).
Local Notation rho x := (positive_one_covector_interior h2 (orient x) last).

(** Source for [subgraph_vertical_orientation_value]: the graph
    vector contracted by DY_(n+1), in the proof of Federer 4.5.9,
    p. 487, is the exterior image by Dg of the source vector
    contracted by Df. Supporting lemma by 1.6.5, pp. 25–26. *)
Lemma subgraph_vertical_orientation_value x (L : Hom Z R^o) :
  has_norm_differential NZ NA setT f x L ->
  rho x = exterior_power_map (hom_as_linear (DG L)) d
    (positive_one_covector_interior h2 top (one_form L)).
Proof.
move=> hL.
rewrite (subgraph_graph_orientation_value hL).
pose E := hom_as_linear (DG L).
have h := @left_interior_natural R h2 Z X E 1 n (ltn0Sn d) top last.
rewrite subgraph_graph_differential_last in h.
apply: val_inj.
change (component_val (positive_one_covector_interior h2
    (exterior_power_map E n top) last) = exterior_algebra_map E
    (component_val (positive_one_covector_interior h2 top (one_form L)))).
rewrite /positive_one_covector_interior !exterior_reindexE.
rewrite -h.
by [].
Qed.

(** Source for [subgraph_vertical_projection_value]: the projected
    vertical contraction in the p. 487 formulas of Federer 4.5.9 is
    the source top vector contracted by Df. This uses p o Dg = 1
    and the exterior composition law of 1.3.1, pp. 12–14. *)
Lemma subgraph_vertical_projection_value x (L : Hom Z R^o) :
  has_norm_differential NZ NA setT f x L ->
  exterior_power_map (hom_as_linear p) d (rho x) =
    positive_one_covector_interior h2 top (one_form L).
Proof.
move=> hL.
rewrite (subgraph_vertical_orientation_value hL)
  exterior_power_map_composition.
have eP v : linear_comp (hom_as_linear p) (hom_as_linear (DG L)) v =
    linear_id Z v.
  change (p ((DG L) v) = v).
  by rewrite subgraph_graph_differential_block subgraph_join_projection.
by rewrite (exterior_power_map_ext eP) exterior_power_map_identity.
Qed.

Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.

(** Source for [subgraph_graph_vertical_contraction_action]: the
    action considered in the bound for S contracted with DY_(n+1),
    Federer 4.5.9, p. 487. The test form is paired with the contracted
    graph orientation and integrated against Lebesgue measure. *)
Lemma subgraph_graph_vertical_contraction_action (psi : DT d) :
  is_measure_integral Leb
    (real_total_integrand (fun x => pairing (rho x) (tv d psi (g x))))
    (cv d (con S) psi)%:E.
Proof.
rewrite current_contraction_evaluation.
pose phi := @current_test_form_product R h2 (n + 1) 1 d setT hU alpha psi.
fold phi.
have hI := subgraph_graph_lebesgue_action hLip phi.
have e : (fun x => pairing (orient x) (tv n phi (g x))) =
    (fun x => pairing (rho x) (tv d psi (g x))).
  apply: funext => x.
  rewrite /phi (@current_test_form_product_values R h2 (n + 1) 1 d setT hU
    alpha psi (g x) Logic.I)
    normal_top_last_form_value current_positive_interior_pairing.
  by [].
by rewrite e in hI.
Qed.

End SubgraphVerticalContraction.
