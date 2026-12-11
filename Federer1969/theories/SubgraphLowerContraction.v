(** Federer (1969), 4.5.9, p. 487. The first two test identities
    evaluate the lower-coordinate contractions of the graph current,
    with and without the height factor. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  AlternatingForms AlternatingPairing AlternatingZero Bilinear CurrentSpaces
  CurrentContraction CurrentConstantFields CurrentDegreeTransport
  CurrentTestFormProduct CurrentScalarFormProduct
  LipschitzUP EuclideanLebesgueDimensions MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureIntegralAlmostEquality
  SummableRealFunctionUP NormalTopSlabForm NormalTopForms NormalTopStatement
  SubgraphCurrentBoundary SubgraphGraphMap SubgraphDifferentiableAlmost
  SubgraphGraphOrientation SubgraphGraphCoordinateForms
  SubgraphGraphLebesgueAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphLowerContraction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation D m := (@current_test_space R h2 (n + 1) setT hU m).
Local Notation E m := (@current_smooth_space R h2 (n + 1) setT hU m).
Local Notation tv m := (@current_test_value R h2 (n + 1) setT hU m).
Local Notation sv m := (@current_smooth_value R h2 (n + 1) setT hU m).
Local Notation cv m := (@current_value R h2 (n + 1) setT hU m).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation lower := (@normal_top_lower_covector R h2 n).
Local Notation con a := (@current_contraction R h2 (n + 1) n 0 setT hU a).
Local Notation const :=
  (@current_constant_form R h2 (n + 1) setT hU n lower).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation S := (@subgraph_current_boundary R h2 n f).
Local Notation g := (subgraph_graph_map f).
Local Notation T := (@current_degree_transport R h2 (n + 1) setT hU
  n (n + 0) (esym (addn0 n)) S).

(** Source for [subgraph_graph_lower_contraction_action]: the two
    lower-coordinate formulas of Federer 4.5.9, p. 487, share the same
    evaluation of the graph vector. Multiplying the lower covector by
    a scalar adds that scalar to the coefficient in the integral. *)
Lemma subgraph_graph_lower_contraction_action (a : E n) (k : Z -> R)
    (psi : D 0) :
  (forall x, sv n a (g x) = k x *: lower) ->
  is_measure_integral Leb
    (real_total_integrand (fun x => k x * zero_form_value (tv 0 psi (g x))))
    (cv 0 (con a T) psi)%:E.
Proof.
move=> ha.
rewrite current_contraction_evaluation current_degree_reverse_evaluation.
pose phi := @current_test_degree_transport R h2 (n + 1) setT hU
  (n + 0) n (addn0 n)
  (@current_test_form_product R h2 (n + 1) n 0 setT hU a psi).
fold phi.
have hm := euclidean_lebesgue_is_measure R n.
apply: (measure_integral_almost_equal hm
  (subgraph_graph_lebesgue_action hLip phi)).
apply: (measure_almost_everywhere_mono hm _
  (subgraph_differentiable_almost hLip)) => x [L hL].
exists (k x * zero_form_value (tv 0 psi (g x)))%:E.
split; last exact/real_total_integrand_graph.
apply/real_total_integrand_graph; congr (_%:E).
rewrite /phi current_test_degree_transport_values
  (@current_test_form_product_values R h2 (n + 1) n 0 setT hU
    a psi (g x) Logic.I) ha.
rewrite -{1}(zero_form_valueK (tv 0 psi (g x))) current_form_wedge_zero_scalar.
rewrite !(linZ ((@pairing_bilinear R X R^o n).2 _))
  (@subgraph_graph_orientation_lower R h2 n f x L hL).
rewrite scalerA.
change ((zero_form_value (tv 0 psi (g x)) * k x) * 1 =
  k x * zero_form_value (tv 0 psi (g x))).
by rewrite mulr1 mulrC.
Qed.

(** Source for [subgraph_graph_height_contraction_action]: the first
    display on p. 487 of Federer 4.5.9, giving the contraction with
    Y_(n+1) DY_1 ^ ... ^ DY_n as the integral with density f along g. *)
Lemma subgraph_graph_height_contraction_action (psi : D 0) :
  is_measure_integral Leb
    (real_total_integrand (fun x => f x * zero_form_value (tv 0 psi (g x))))
    (cv 0 (@normal_top_lower_current R h2 n S) psi)%:E.
Proof.
apply: subgraph_graph_lower_contraction_action => x.
by rewrite normal_top_lower_form_value subgraph_graph_height.
Qed.

(** Source for [subgraph_graph_base_contraction_action]: the second
    display on p. 487 of Federer 4.5.9, giving the contraction with
    DY_1 ^ ... ^ DY_n as the unweighted Lebesgue integral along g. *)
Lemma subgraph_graph_base_contraction_action (psi : D 0) :
  is_measure_integral Leb
    (real_total_integrand (fun x => zero_form_value (tv 0 psi (g x))))
    (cv 0 (con const T) psi)%:E.
Proof.
have h := @subgraph_graph_lower_contraction_action const (fun _ => 1) psi.
rewrite (funext (fun x => mul1r (zero_form_value (tv 0 psi (g x))))) in h.
apply: h => x.
by rewrite current_constant_form_values // scale1r.
Qed.

End SubgraphLowerContraction.
