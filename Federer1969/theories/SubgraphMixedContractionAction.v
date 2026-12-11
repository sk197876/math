(** Federer (1969), 4.5.9, p. 487. Pairing the graph orientation with
    lower coordinate covectors followed by the last coordinate covector
    gives the scalar action of the mixed-coordinate contraction. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanCoordinateForms
  FiniteCoordinates FiniteExteriorPowers
  ExteriorGrading ExteriorMaps ExteriorHomogeneousProducts GradedComponents
  AlternatingForms AlternatingPairing AlternatingDual AlternatingProduct
  AlternatingSum BoundedHom HomogeneousHom
  AlternatingExtension AlternatingZero Bilinear ScalarCoefficients
  OneFormProducts OneFormIdentification OneFormLinear
  CovectorProductNaturality ComassWedgeSymmetry
  OneCovectorInterior CurrentPositiveInteriorPairing LipschitzUP
  CurrentSpaces CurrentConstantFields CurrentDegreeTransport
  CurrentContraction CurrentTestFormProduct CurrentScalarFormProduct
  CurrentBoundary EuclideanLebesgueDimensions MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopCoefficient
  SubgraphCurrentBoundary SubgraphGraphMap SubgraphGraphOrientation
  SubgraphGraphLebesgueAction SubgraphVerticalContraction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphMixedContractionAction.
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
Local Notation dt j := (@current_test_space R h2 (n + 1) setT hU j).
Local Notation tv j := (@current_test_value R h2 (n + 1) setT hU j).
Local Notation cv j := (@current_value R h2 (n + 1) setT hU j).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation p := (@normal_top_projection R n).
Local Notation last := (@normal_top_last_covector R n).
Local Notation rho z := (positive_one_covector_interior h2 z last).
Local Notation projrho z := (exterior_power_map (hom_as_linear p) d (rho z)).
Local Notation wedge := (form_wedge h2 (scalar_bilinear R)).

(** Source for [subgraph_omitted_covector]: the ordered product of
    DX_1, ..., DX_n omitting DX_i, Federer 4.5.9, p. 487. Here lift i
    is the increasing inclusion of the positions other than i. *)
Definition subgraph_omitted_covector (i : 'I_n) : A_m Z R^o d :=
  one_forms_wedge h2 (scalar_bilinear R) (1 : R^o)
    (fun j => @euclidean_coordinate_form R n (lift i j)).

(** Source for [subgraph_omitted_covector_pullback]: the lower
    coordinate factors in the last test formula of Federer 4.5.9,
    p. 487, are pullbacks by p of the corresponding DX factors. *)
Lemma subgraph_omitted_covector_pullback (i : 'I_n) :
  A_m_dual (hom_as_linear p) (subgraph_omitted_covector i) =
  one_forms_wedge h2 (scalar_bilinear R) (1 : R^o)
    (fun j => @euclidean_coordinate_form R (n + 1) (lshift 1 (lift i j))).
Proof.
rewrite /subgraph_omitted_covector one_forms_wedge_natural.
congr (one_forms_wedge _ _ _ _); apply: funext => j.
apply: one_hom_injective; apply: hom_ext => v.
rewrite !one_homE A_m_dualE.
have -> : map_tuple (hom_as_linear p) [tuple v] = [tuple p v]
  by apply: val_inj.
rewrite /euclidean_coordinate_form !one_formE.
change (p v (lift i j) = v (lshift 1 (lift i j))).
by rewrite /normal_top_projection /euclidean_first_block_map /= ffunE.
Qed.

(** Source for [subgraph_mixed_covector]: the last mixed-coordinate
    form of Federer 4.5.9, p. 487, is the product of the surviving
    lower coordinate factors followed by DY_(n+1). The degree d + 1
    is identified with n. The definition accepts any lower d-form. *)
Definition subgraph_mixed_covector (eta : A_m Z R^o d) : A_m X R^o n :=
  form_reindex (addn1 d) (wedge (A_m_dual (hom_as_linear p) eta) last).

(** Source for [subgraph_wedge_last_pairing]: moving the last factor
    past the preceding d factors in the mixed test formula of Federer
    4.5.9, p. 487, produces the sign (-1)^d by 1.4.2, p. 19.
    Supporting lemma for both the source and graph pairings. *)
Local Lemma subgraph_wedge_last_pairing (V : lmodType R)
    (z : exterior_power V n) (eta : A_m V R^o d)
    (theta : A_m V R^o 1) :
  pairing z (form_reindex (addn1 d) (wedge eta theta)) =
  (-1 : R)^+d * pairing (positive_one_covector_interior h2 z theta) eta.
Proof.
rewrite current_positive_interior_pairing.
change (form_include (form_reindex (addn1 d) (wedge eta theta))
  (component_val z) =
  (-1 : R)^+d * form_include (wedge theta eta) (component_val z)).
rewrite (@form_reindex_include R V _ _ (addn1 d)).
rewrite (@form_wedge_reindex_swap R h2 V d 1%N) muln1.
rewrite (linZ (@form_include_linear R V R^o (d + 1))) hom_finite_scaleE.
by rewrite (@form_reindex_include R V _ _ (addnC 1 d)).
Qed.

(** Source for [subgraph_mixed_covector_pairing]: the mixed pairing
    in Federer 4.5.9, p. 487. Its sign comes from moving DY_(n+1)
    past the d lower covectors. The remaining pairing contracts by
    DY_(n+1) then projects by p, by 1.4.1 and 4.1.7. *)
Lemma subgraph_mixed_covector_pairing (z : exterior_power X n)
    (eta : A_m Z R^o d) :
  pairing z (subgraph_mixed_covector eta) =
  (-1 : R)^+d * pairing (projrho z) eta.
Proof.
by rewrite /subgraph_mixed_covector subgraph_wedge_last_pairing
  A_m_dual_pairing.
Qed.

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation S := (@subgraph_current_boundary R h2 n f).
Local Notation g := (subgraph_graph_map f).
Local Notation orient := (subgraph_graph_orientation f).
Local Notation wide := (@current_degree_transport R h2 (n + 1) setT hU
  n (n + 0) (esym (addn0 n)) S).
Local Notation constant a :=
  (@current_constant_form R h2 (n + 1) setT hU n a).
Local Notation con a := (@current_contraction R h2 (n + 1) n 0 setT hU a).
Local Notation scalar psi y := (zero_form_value (tv 0 psi y)).

(** Source for [subgraph_mixed_covector_differential_pairing]: the
    middle line of the mixed-coordinate test formula in Federer
    4.5.9, p. 487. The graph pairing equals the source pairing with
    the surviving lower coordinate factors followed by Df. *)
Lemma subgraph_mixed_covector_differential_pairing (eta : A_m Z R^o d)
    x (L : Hom Z R^o) :
  has_norm_differential NZ NA setT f x L ->
  pairing (orient x) (subgraph_mixed_covector eta) =
  pairing top (form_reindex (addn1 d) (wedge eta (one_form L))).
Proof.
move=> hL.
by rewrite subgraph_mixed_covector_pairing
  (@subgraph_vertical_projection_value R h2 d f x L hL)
  subgraph_wedge_last_pairing.
Qed.

(** Source for [subgraph_mixed_graph_contraction_action]: the last
    scalar test formula in Federer 4.5.9, p. 487, before identification
    with the base boundary. For eta the omitted-coordinate covector,
    its signed pairing with the projected vertical contraction is
    integrated against the scalar test pulled back along the graph. *)
Lemma subgraph_mixed_graph_contraction_action (eta : A_m Z R^o d)
    (psi : dt 0) :
  is_measure_integral Leb (real_total_integrand (fun x =>
    scalar psi (g x) * ((-1 : R)^+d * pairing (projrho (orient x)) eta)))
    (cv 0 (con (constant (subgraph_mixed_covector eta)) wide) psi)%:E.
Proof.
rewrite current_contraction_evaluation current_degree_reverse_evaluation.
pose phi := @current_test_degree_transport R h2 (n + 1) setT hU
  (n + 0) n (addn0 n)
  (@current_test_form_product R h2 (n + 1) n 0 setT hU
    (constant (subgraph_mixed_covector eta)) psi).
fold phi.
have hGraph := subgraph_graph_lebesgue_action hLip phi.
have e : (fun x => pairing (orient x) (tv n phi (g x))) =
    (fun x => scalar psi (g x) *
      ((-1 : R)^+d * pairing (projrho (orient x)) eta)).
  apply: funext => x.
  rewrite /phi current_test_degree_transport_values
    (@current_test_form_product_values R h2 (n + 1) n 0 setT hU
      (constant (subgraph_mixed_covector eta)) psi (g x) Logic.I)
    (@current_constant_form_values R h2 (n + 1) setT hU n
      (subgraph_mixed_covector eta) (g x) Logic.I).
  rewrite -{1}(zero_form_valueK (tv 0 psi (g x)))
    current_form_wedge_zero_scalar.
  by rewrite (linZ ((@pairing_bilinear R X R^o n).2 _))
    subgraph_mixed_covector_pairing.
by rewrite e in hGraph.
Qed.

Local Notation hV := (@normal_top_base_interior R n).
Local Notation base_test := (@current_test_space R h2 n setT hV d).
Local Notation base_value :=
  (@current_test_value R h2 n setT hV d).
Local Notation base_current := (@current_space R h2 n setT hV n).
Local Notation boundary := (@current_boundary R h2 n d setT hV).
Local Notation boundary_value :=
  (@current_value R h2 n setT hV d).

(** Source for [subgraph_mixed_graph_boundary_test]: the last test
    formula of Federer 4.5.9, p. 487, when the scalar test pulled
    back along the graph times the omitted-coordinate covector is
    a base test. The printed (-1)^(n-1) becomes (-1)^n, because the
    projected last-coordinate contraction has action -dT. *)
Lemma subgraph_mixed_graph_boundary_test (eta : A_m Z R^o d)
    (psi : dt 0) (phi : base_test) (T : base_current) :
  (forall x, base_value phi x = scalar psi (g x) *: eta) ->
  is_measure_integral Leb (real_total_integrand (fun x =>
    pairing (projrho (orient x)) (base_value phi x)))
    (- boundary_value (boundary T) phi)%:E ->
  cv 0 (con (constant (subgraph_mixed_covector eta)) wide) psi =
    (-1 : R)^+n * boundary_value (boundary T) phi.
Proof.
move=> hValues hBoundary.
have hScaled := @real_total_integral_scale R Z Leb
  (euclidean_lebesgue_is_measure R n) _
  (- boundary_value (boundary T) phi) ((-1 : R)^+d) hBoundary.
have e : (fun x => (-1 : R)^+d *
      pairing (projrho (orient x)) (base_value phi x)) =
    (fun x => scalar psi (g x) *
      ((-1 : R)^+d * pairing (projrho (orient x)) eta)).
  apply: funext => x.
  by rewrite hValues (linZ ((@pairing_bilinear R Z R^o d).2 _)) mulrCA.
rewrite e in hScaled.
have hGraph := subgraph_mixed_graph_contraction_action eta psi.
rewrite (EFin_inj (measure_integral_unique hGraph hScaled)).
by rewrite exprSr -mulrA mulN1r.
Qed.

End SubgraphMixedContractionAction.
