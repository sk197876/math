(** Federer (1969), 4.5.9(6), pp. 482 and 488-489. The base top test
    pulled back by p and multiplied by a smooth height cutoff is an
    actual compact ambient test. On a Lipschitz graph its coordinate
    coefficient is multiplied by the cutoff at the graph height. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear TensorUP RealNormUP NormMetric
  NormDifferentialUP NormDifferentialLinear NormFiniteLinearBound
  NormRegularity NormRegularityOperations InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanBlockCoordinates
  EuclideanBlockLinearMaps FiniteCoordinates
  ExteriorMaps ExteriorMapScaling AlternatingForms AlternatingDual
  AlternatingPairing ZeroFormScalarProduct CurrentSpaces CurrentDomain
  CurrentZeroCovectorMaps CurrentCoefficientNorms SmoothTestSpaces
  SmoothFormPullbackUP SmoothFormPullbackSealed SmoothCurrentFormProduct
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopCoefficient
  NormalTopCutoff NormalTopCutoffDerivative NormalTopCutoffSupport
  NormalTopPullbackField NormalTopIntegrable
  EuclideanLebesgueDimensions MeasureIntegralUP MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralAlmostEquality SummableRealFunctionUP
  LipschitzUP
  SubgraphCurrentBoundary SubgraphCurrentDetermined SubgraphGraphMap
  SubgraphGraphDifferential SubgraphGraphOrientation
  SubgraphGraphCoordinateForms
  SubgraphGraphLebesgueAction SubgraphDifferentiableAlmost.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphCutoffTopTest.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation N := (n + 1)%N.
Local Notation X := (R_n R N).
Local Notation Z := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation NA := (fun t : R^o => `|t|).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation E m := (@current_smooth_space R h2 N setT hU m).
Local Notation ev m := (@current_smooth_value R h2 N setT hU m).
Local Notation hE m := (@current_smooth_space_laws R h2 N setT hU m).
Local Notation hB := (@current_smooth_space_laws R h2 n setT hV n).
Local Notation DX := (@current_test_space R h2 N setT hU n).
Local Notation DZ := (@current_test_space R h2 n setT hV n).
Local Notation tvX := (@current_test_value R h2 N setT hU n).
Local Notation tvZ := (@current_test_value R h2 n setT hV n).
Local Notation cvX := (@current_value R h2 N setT hU n).
Local Notation UT := (current_domain R N setT).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation prod k m := (@smooth_current_form_product R h2 N k m setT hU).
Local Notation zf := (@current_scalar_zero_form R N).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation DG D := (@euclidean_first_injection_map R n 1 +
  hom_comp (@subgraph_vertical R n) D).

(** Source for [subgraph_cutoff_projection_class]: the projection in
    Federer 4.5.9, p. 482, acts on smooth forms as in 4.1.7, p. 359. *)
Local Lemma subgraph_cutoff_projection_class :
  norm_class_all_orders hNX hNZ setT p.
Proof.
move=> k; apply: norm_class_linear; first exact: hU.
exact: (norm_finite_linear_bounded hNX hNZ (@coordinate_basisP R N) p).
Qed.

Local Notation pull := (@SmoothFormPullback.operator R h2 N n n
  setT setT hU hV p (fun _ _ => I) subgraph_cutoff_projection_class).
Local Notation pullL := (@SmoothFormPullback.laws R h2 N n n
  setT setT hU hV p (fun _ _ => I) subgraph_cutoff_projection_class).

Variable phi : DZ.
Variable b : E 0.
Variable k : R -> R.
Hypothesis hb : forall y, ev 0 b y = zf (k (Y y)).
Variable r : R.
Hypothesis hr : forall t, k t != 0 -> `|t| <= r.
Local Notation B := (prod 0 n b (pull (smooth_test_inclusion hB phi))).

(** Source for [subgraph_cutoff_top_form_value]: the smooth form
    k(Y) p^# phi has the indicated value by 4.1.6, p. 354, and 4.1.7,
    p. 359. This is the form tested in Federer 4.5.9(6), pp. 488-489. *)
Local Lemma subgraph_cutoff_top_form_value y :
  ev n B y = k (Y y) *: A_m_dual (hom_as_linear p) (tvZ phi (p y)).
Proof.
rewrite (@smooth_current_form_product_values
  R h2 N 0 n setT hU b _ y I) hb original_zero_form_wedge_scalar.
rewrite (smooth_form_pullback_values pullL (x := y) _ I
  (norm_differential_linear hNX hNZ (hU I)
    (norm_finite_linear_bounded hNX hNZ (@coordinate_basisP R N) p))).
by [].
Qed.

(** Source for [subgraph_cutoff_top_test_exists]: the cutoff form
    k(Y) p^# phi of Federer 4.5.9(6), pp. 488-489, has compact support by
    the cylinder argument of 4.5.8, p. 481. Supporting lemma. *)
Local Lemma subgraph_cutoff_top_test_exists :
  exists psi : DX, smooth_test_inclusion (hE n) psi = B.
Proof.
apply: (normal_top_test_lift (r := r)
  (@normal_top_pullback_support_compact R h2 n n phi)) => y.
rewrite subgraph_cutoff_top_form_value.
case: (eqVneq (k (Y y)) 0) => [->|hy]; first by rewrite scale0r eqxx.
pose v := (exist _ y (in_setT y) : UT).
case: (pselect (@normal_top_cylinder R n
  (@normal_top_pullback_support R h2 n n phi) v)) => hC.
  by move=> _; split; [exact: hC | exact: hr (Y y) hy].
have e :
    A_m_dual (hom_as_linear p) (tvZ phi (p y)) =
    @normal_top_pullback_field R h2 n n phi v by [].
by rewrite e (@normal_top_pullback_field_zero R h2 n n phi v hC)
  scaler0 eqxx.
Qed.

(** Source for [subgraph_cutoff_top_test]: the actual compact test
    k(Y) p^# phi used in Federer 4.5.9(6), pp. 488-489. Definition. *)
Definition subgraph_cutoff_top_test : DX :=
  projT1 (cid subgraph_cutoff_top_test_exists).

(** Source for [subgraph_cutoff_top_test_value]: the cutoff top test of
    Federer 4.5.9(6), pp. 488-489, has the original pullback values. *)
Lemma subgraph_cutoff_top_test_value y :
  tvX subgraph_cutoff_top_test y =
    k (Y y) *: A_m_dual (hom_as_linear p) (tvZ phi (p y)).
Proof.
rewrite -subgraph_cutoff_top_form_value.
change (ev n (smooth_test_inclusion (hE n) subgraph_cutoff_top_test) y =
  ev n B y).
by rewrite /subgraph_cutoff_top_test (projT2 (cid
  subgraph_cutoff_top_test_exists)).
Qed.

Variable f : Z -> R.
Local Notation g := (subgraph_graph_map f).
Local Notation S := (@subgraph_current_boundary R h2 n f).

(** Source for [subgraph_cutoff_top_test_graph_pairing]: at a point of
    differentiability of f, p o Dg is the identity by the graph
    formula of 4.5.9(1), p. 486. Thus the graph pairing in the test
    for (6), pp. 488-489, is k(f(x)) times the base top coefficient. *)
Lemma subgraph_cutoff_top_test_graph_pairing x (D : Hom Z R^o) :
  has_norm_differential NZ NA setT f x D ->
  pairing (subgraph_graph_orientation f x)
    (tvX subgraph_cutoff_top_test (g x)) = k (f x) * coef phi x.
Proof.
move=> hD.
rewrite subgraph_cutoff_top_test_value
  subgraph_graph_projection subgraph_graph_height.
rewrite (linZ ((@pairing_bilinear R X R^o n).2 _)).
rewrite (subgraph_graph_orientation_value hD) A_m_dual_pairing.
have hId v : linear_comp (hom_as_linear p) (hom_as_linear (DG D)) v =
    linear_id Z v.
  change (p (DG D v) = v).
  by rewrite subgraph_graph_differential_block subgraph_join_projection.
rewrite exterior_power_map_composition
  (@exterior_power_map_ext R Z Z _ _ hId)
  exterior_power_map_identity.
by rewrite subgraph_current_coefficient_pairing.
Qed.

(** Source for [subgraph_cutoff_top_test_graph_action]: the actual
    graph current of a locally Lipschitz f in Federer 4.5.9(1), p. 486,
    acts on the test used for (6), pp. 488-489, by the base integral. *)
Lemma subgraph_cutoff_top_test_graph_action
    (hLip : @is_locally_metric_lipschitz R EZ (real_norm_metric_space hNA)
      setT f) :
  is_measure_integral Leb
    (real_total_integrand (fun x => k (f x) * coef phi x))
    (cvX S subgraph_cutoff_top_test)%:E.
Proof.
have hm := euclidean_lebesgue_is_measure R n.
apply: (measure_integral_almost_equal hm
  (subgraph_graph_lebesgue_action hLip subgraph_cutoff_top_test)).
apply: (measure_almost_everywhere_mono hm _
  (subgraph_differentiable_almost hLip)) => x [D hD].
exists (k (f x) * coef phi x)%:E.
split; last exact/real_total_integrand_graph.
apply/real_total_integrand_graph.
by rewrite (subgraph_cutoff_top_test_graph_pairing hD).
Qed.
End SubgraphCutoffTopTest.

Section SubgraphBetaTopTest.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation N := (n + 1)%N.
Local Notation Z := (R_n R n).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation DX := (@current_test_space R h2 N setT hU n).
Local Notation DZ := (@current_test_space R h2 n setT hV n).
Local Notation tvX := (@current_test_value R h2 N setT hU n).
Local Notation tvZ := (@current_test_value R h2 n setT hV n).
Local Notation cvX := (@current_value R h2 N setT hU n).
Local Notation ev0 := (@current_smooth_value R h2 N setT hU 0%N).
Local Notation prod := (@smooth_current_form_product R h2 N 0%N 0%N setT hU).
Local Notation bf := (@normal_top_cutoff_form R h2 n).
Local Notation Yf := (@normal_top_height_form R h2 n).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation zf := (@current_scalar_zero_form R N).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation Leb := (@euclidean_lebesgue_measure R n).

Variable phi : DZ.
Variable j : nat.
Local Notation beta := (@normal_top_cutoff R j.+1).

(** Source for [subgraph_beta_top_support]: the cutoff of Federer
    4.5.8, p. 481, vanishes at heights of modulus at least 2(j+1).
    Supporting lemma for both tests in 4.5.9(6), pp. 488-489. *)
Local Lemma subgraph_beta_top_support t : beta t != 0 ->
  `|t| <= 2 * j.+1%:R.
Proof.
move=> hb; rewrite leNgt; apply/negP=> ht.
move/eqP: hb; apply.
exact: (@normal_top_cutoff_outer R j.+1 t (ltn0Sn j) (ltW ht)).
Qed.

(** Source for [subgraph_beta_height_top_support]: the height times
    the cutoff still vanishes outside the same slab, as needed in
    Federer 4.5.9(6), pp. 488-489. *)
Local Lemma subgraph_beta_height_top_support t : beta t * t != 0 ->
  `|t| <= 2 * j.+1%:R.
Proof.
rewrite mulf_eq0 negb_or=> /andP [hBeta _].
exact: subgraph_beta_top_support hBeta.
Qed.

(** Source for [subgraph_beta_height_form_value]: the smooth scalar
    multiplier beta_{j+1}(Y)Y in Federer 4.5.9(6), pp. 488-489. *)
Local Lemma subgraph_beta_height_form_value y :
  ev0 (prod (bf j) Yf) y = zf (beta (Y y) * Y y).
Proof.
rewrite (@smooth_current_form_product_values
  R h2 N 0%N 0%N setT hU (bf j) Yf y I)
  normal_top_cutoff_form_value normal_top_height_form_value
  original_zero_form_wedge_scalar.
by rewrite -linearZ.
Qed.

(** Source for [subgraph_beta_top_test]: beta_{j+1}(Y) p^# phi in
    Federer 4.5.9(6), pp. 488-489. Definition. *)
Definition subgraph_beta_top_test : DX :=
  @subgraph_cutoff_top_test R h2 n phi (bf j) beta
    (@normal_top_cutoff_form_value R h2 n j)
    (2 * j.+1%:R) subgraph_beta_top_support.

(** Source for [subgraph_beta_height_top_test]: beta_{j+1}(Y)Y p^# phi
    in Federer 4.5.9(6), pp. 488-489. Definition. *)
Definition subgraph_beta_height_top_test : DX :=
  @subgraph_cutoff_top_test R h2 n phi (prod (bf j) Yf)
    (fun t => beta t * t) subgraph_beta_height_form_value
    (2 * j.+1%:R) subgraph_beta_height_top_support.

(** Source for [subgraph_beta_top_test_values]: both compact test
    values in Federer 4.5.9(6), pp. 488-489. *)
Lemma subgraph_beta_top_test_values y :
  tvX subgraph_beta_top_test y =
    beta (Y y) *: A_m_dual (hom_as_linear p) (tvZ phi (p y)) /\
  tvX subgraph_beta_height_top_test y =
    (beta (Y y) * Y y) *: A_m_dual (hom_as_linear p) (tvZ phi (p y)).
Proof.
split; exact: subgraph_cutoff_top_test_value.
Qed.

(** Source for [subgraph_beta_top_test_graph_actions]: the two tests
    in Federer 4.5.9(6), pp. 488-489, evaluated on the signed boundaries
    of locally Lipschitz subgraphs by (1), p. 486. *)
Lemma subgraph_beta_top_test_graph_actions (f : Z -> R)
    (hLip : @is_locally_metric_lipschitz R EZ (real_norm_metric_space hNA)
      setT f) :
  is_measure_integral Leb
    (real_total_integrand (fun x => beta (f x) * coef phi x))
    (cvX (@subgraph_current_boundary R h2 n f) subgraph_beta_top_test)%:E /\
  is_measure_integral Leb
    (real_total_integrand (fun x => (beta (f x) * f x) * coef phi x))
    (cvX (@subgraph_current_boundary R h2 n f)
      subgraph_beta_height_top_test)%:E.
Proof.
split; exact: subgraph_cutoff_top_test_graph_action hLip.
Qed.
End SubgraphBetaTopTest.
