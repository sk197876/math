(** Federer (1969), 4.5.9 (6), pp. 488–489. The compact scalar tests
    obtained by cutting off the pullback of a base test coefficient
    converge in the normalized pairing against a represented current
    whose projected variation is Radon. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormRegularityLinearMaps NormDifferentialLinear
  NormFiniteLinearBound
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  AlternatingForms AlternatingDual AlternatingZero AlternatingProduct
  ScalarCoefficients ZeroFormScalarProduct CovectorProducts OneFormProductHead
  RealFunctionalNormUP MultivectorDualSealed CurrentDualNorm
  EuclideanTopCurrentMass CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion CurrentZeroCovectorMaps SmoothFunctionSpaceUP
  SmoothFunctionSpaceLaws SmoothTestSpaces SmoothTestEvaluation
  DistributionVariationDomain SmoothCurrentFormProduct
  RealMetricBackground ScalarApproximateTargetTopology
  CompactSupportUniformBound NormalTopSlab NormalTopSlabForm NormalTopCutoff
  NormalTopCoefficient NormalTopCutoffDerivative NormalTopCutoffSupport
  NormalTopPullbackField NormalTopPullbackForm NormalTopForms
  NormalTopStatement NormalTopFunctional
  NormalTopIntegrable NormalTopCylinderLimit RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP ExtendedRealOrderLimit CurrentContraction
  CurrentDegreeTransport CurrentTestFormProduct CurrentScalarFormProduct
  CurrentConstantFields CurrentDiracDensity CurrentPrefixVectorMass
  CurrentPushforwardDirac SubgraphCutoffScalarIntegrability
  SubgraphCutoffTopTest.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCutoffScalarProjection.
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
Local Notation XT := (real_norm_metric_space hNX).
Local Notation ZT := (real_norm_metric_space hNZ).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation A k := (A_m X R^o k).
Local Notation AZ := (A_m Z R^o n).
Local Notation NA := (@current_form_comass R h2 n n).
Local Notation hNA := (@current_form_comass_real_norm R h2 n n).
Local Notation N0 := (@current_form_comass R h2 N 0%N).
Local Notation hN0 := (@current_form_comass_real_norm R h2 N 0%N).
Local Notation E k := (@current_smooth_space R h2 N setT hU k).
Local Notation ev k := (@current_smooth_value R h2 N setT hU k).
Local Notation hE k := (@current_smooth_space_laws R h2 N setT hU k).
Local Notation hEZ := (@current_smooth_space_laws R h2 n setT hV n).
Local Notation D k := (@current_test_space R h2 N setT hU k).
Local Notation DZ := (@current_test_space R h2 n setT hV n).
Local Notation C k := (@current_space R h2 N setT hU k).
Local Notation tv k := (@current_test_value R h2 N setT hU k).
Local Notation cv k := (@current_value R h2 N setT hU k).
Local Notation tvZ := (@current_test_value R h2 n setT hV n).
Local Notation inc k := (smooth_test_inclusion (hE k)).
Local Notation UT := (current_domain R N setT).
Local Notation dvalues := (@distribution_domain_values R XT setT
  (A 0%N) (D 0%N) (smooth_test_values_hom (hE 0%N))).
Local Notation edX := (@MultivectorDual.evaluation R X 0%N).
Local Notation zf := (@current_scalar_zero_form R N).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation beta j := (@normal_top_cutoff R j.+1).
Local Notation b j y := (beta j (Y y)).
Local Notation K phi := (@normal_top_pullback_support R h2 n n phi).
Local Notation prod := (@smooth_current_form_product R h2 N 0%N 0%N setT hU).
Local Notation rep := (@is_integration_representable_current
  R h2 N 0%N setT hU).

(** Source for [subgraph_projection_scalar_form_exists]: the pullback
    of the scalar test coefficient in Federer 4.5.8, p. 482, used with
    an arbitrary top test in 4.5.9 (6), pp. 488–489. The original degree
    zero form is smooth by the bounded linear maps in 4.1.1, p. 344. *)
Local Lemma subgraph_projection_scalar_form_exists (phi : DZ) :
  exists F : E 0%N, forall y, ev 0%N F y = zf (coef phi (p y)).
Proof.
pose ell := @MultivectorDual.evaluation R Z n (@normal_top_unit_vector R n).
have hEll : norm_bounded_linear NA (fun t : R^o => `|t|) ell.
  exists 1; split; first exact: ler01.
  move=> a.
  have h := real_functional_norm_bound
    (@current_multivector_dual_norm R h2 n n (@normal_top_unit_vector R n)) a.
  by rewrite hom_as_linearE /normal_top_unit_vector
    euclidean_top_current_vector_mass_one in h.
pose L := hom_comp zf ell.
have hL : norm_bounded_linear NA N0 L.
  apply: norm_bounded_linear_compose; first exact: hEll.
  exact: (@current_scalar_zero_form_bounded R h2 N).
have hClass : norm_class_all_orders hNX hN0 setT
    (fun y => L (tvZ phi (p y))).
  move=> k; apply: (@norm_class_postcompose_linear R X AZ (A 0%N)
    NX NA N0 hNX hNA hN0 setT _ L k hL).
  apply: (@norm_class_precompose_linear R X Z AZ NX NZ NA
    hNX hNZ hNA setT _ p k
    (norm_finite_linear_bounded hNX hNZ (@coordinate_basisP R N) p)).
  exact: (smooth_function_evaluation_smooth hEZ).
have [F hF] := smooth_function_evaluation_surjective (hE 0%N) hClass.
by exists F => y; rewrite hF.
Qed.

Local Notation F phi :=
  (projT1 (cid (subgraph_projection_scalar_form_exists phi))).
Local Notation J phi j := (prod (@normal_top_cutoff_form R h2 n j) (F phi)).

(** Source for [subgraph_projection_scalar_weighted_value]: the
    scalar test values of Federer 4.5.9 (6), pp. 488–489, obtained by
    the zero-form product of 4.1.7, p. 355. *)
Local Lemma subgraph_projection_scalar_weighted_value (phi : DZ) j y :
  ev 0%N (J phi j) y = zf (b j y * coef phi (p y)).
Proof.
rewrite (@smooth_current_form_product_values R h2 N 0%N 0%N
  setT hU _ _ y I) normal_top_cutoff_form_value
  (projT2 (cid (subgraph_projection_scalar_form_exists phi)))
  original_zero_form_wedge_scalar.
by rewrite -linearZ.
Qed.

(** Source for [subgraph_projection_scalar_test_exists]: the scalar
    test of Federer 4.5.9 (6), pp. 488–489, has compact support by the
    slab argument of 4.5.8, p. 481. *)
Local Lemma subgraph_projection_scalar_test_exists (phi : DZ) j :
  exists theta : D 0%N, inc 0%N theta = J phi j.
Proof.
apply: (normal_top_test_lift (r := 2 * j.+1%:R)
  (@normal_top_pullback_support_compact R h2 n n phi)) => y.
rewrite subgraph_projection_scalar_weighted_value.
case: (eqVneq (b j y) 0) => [->|hb]; first by rewrite mul0r linear0 eqxx.
have hHeight : `|Y y| <= 2 * j.+1%:R.
  rewrite leNgt; apply/negP => hy.
  move/eqP: hb; apply.
  exact: (@normal_top_cutoff_outer R j.+1 (Y y) (ltn0Sn j) (ltW hy)).
case: (pselect ((set_val @` K phi) (p y : ZT))) => hP.
  by move=> _; split.
have hZero : coef phi (p y) = 0.
  apply: normal_top_coefficient_support => hCarrier.
  by apply: hP; exists (@normal_top_point R n (p y)).
by rewrite hZero mulr0 linear0 eqxx.
Qed.

(** Source for [subgraph_projection_scalar_test]: the actual compact
    scalar test in Federer 4.5.9 (6), pp. 488–489. Definition. *)
Definition subgraph_projection_scalar_test (phi : DZ) j : D 0%N :=
  projT1 (cid (subgraph_projection_scalar_test_exists phi j)).

(** Source for [subgraph_projection_scalar_test_value]: the value of
    the scalar test in Federer 4.5.9 (6), pp. 488–489. *)
Lemma subgraph_projection_scalar_test_value (phi : DZ) j y :
  tv 0%N (subgraph_projection_scalar_test phi j) y =
    zf (b j y * coef phi (p y)).
Proof.
rewrite -subgraph_projection_scalar_weighted_value.
change (ev 0%N (inc 0%N (subgraph_projection_scalar_test phi j)) y =
  ev 0%N (J phi j) y).
by rewrite /subgraph_projection_scalar_test
  (projT2 (cid (subgraph_projection_scalar_test_exists phi j))).
Qed.

Local Notation Eta phi x := (zf (coef phi (p (set_val x)))).

(** Source for [subgraph_scalar_projection_cutoff_limit]: the uncut
    pairing in Federer 4.5.9 (6), pp. 488–489, exists with the original
    normalized density. Its cutoff actions converge by the dominated
    cylinder argument of 4.5.8, pp. 481–482. *)
Theorem subgraph_scalar_projection_cutoff_limit (phi : DZ) (Q : C 0%N) :
  rep Q -> is_radon_measure (normal_top_image (normal_top_variation Q)) ->
  exists a : R,
    is_measure_integral (normal_top_variation Q)
      (real_total_integrand (fun x : UT =>
        edX (normal_top_density Q x) (Eta phi x))) a%:E /\
    extended_order_limit (fun j =>
      (cv 0%N Q (subgraph_projection_scalar_test phi j))%:E) a%:E.
Proof.
move=> hQ hRadon.
have [M [hM hBound]] := compact_support_uniform_bound
  (@subgraph_cutoff_coefficient_compactly_supported R h2 n phi).
have hZeroC : continuous
    (fun c : real_line_metric R => (zf c : real_norm_metric_space hN0)).
  have hL := @norm_bounded_linear_continuous R R^o (A 0%N)
    (fun c : R^o => `|c|) N0 (@scalar_absolute_value_norm R) hN0 zf
    (@current_scalar_zero_form_bounded R h2 N).
  move=> c; exact: (continuous_comp
    (@real_scalar_norm_identity_continuous R c) (hL c)).
have hEtaC : continuous
    (fun x : UT => (Eta phi x : real_norm_metric_space hN0)).
  move=> x.
  have hComp := continuous_comp (@normal_top_lower_continuous R n x)
    (@normal_top_coefficient_continuous R h2 n phi (p (set_val x))).
  exact: (continuous_comp hComp (hZeroC _)).
have hEtaB (x : UT) : N0 (Eta phi x) <= M.
  by rewrite current_zero_form_coefficient_norm
    current_scalar_zero_form_inverse; exact: hBound.
have hEta0 x : ~ normal_top_cylinder (K phi) x -> Eta phi x = 0.
  move=> hx; suff -> : coef phi (p (set_val x)) = 0 by rewrite linear0.
  apply: normal_top_coefficient_support => hCarrier.
  by apply: hx; exists (@normal_top_point R n (p (set_val x))).
have hK := @normal_top_pullback_support_compact R h2 n n phi.
have [a [hInt _]] := @normal_top_form_integral R h2 n 0%N Q hQ hRadon
  (fun x => Eta phi x) (K phi) M hK hEtaC hEtaB hEta0.
exists a; split; first exact: hInt.
pose c j (x : UT) := b j (set_val x).
have hVal j x : dvalues (subgraph_projection_scalar_test phi j) x =
    c j x *: Eta phi x.
  change (tv 0%N (subgraph_projection_scalar_test phi j) (set_val x) =
    c j x *: Eta phi x).
  by rewrite subgraph_projection_scalar_test_value -linearZ.
have hRange j x : `|c j x| <= 1.
  have /andP [h0 h1] := @normal_top_cutoff_range R j.+1 (Y (set_val x)).
  by rewrite /c (ger0_norm h0).
have hEventually x : exists J0, forall j, (J0 <= j)%N -> c j x = 1.
  have [J0 hJ] := @normal_top_cutoff_eventually R (Y (set_val x)).
  exists J0 => j hj; apply: hJ; exact: leq_trans hj (leqnSn j).
have h := @normal_top_cutoff_limit R h2 n 0%N Q hQ hRadon
  (fun x => Eta phi x) (K phi) M hK hEtaC hEtaB hEta0
  (subgraph_projection_scalar_test phi) c 1 1 a ler01
  hVal hRange hEventually hInt.
by rewrite mul1r in h.
Qed.

Local Notation lower := (@normal_top_lower_covector R h2 n).
Local Notation const := (@current_constant_form R h2 N setT hU n lower).
Local Notation con F := (@current_contraction R h2 N n 0%N setT hU F).
Local Notation cast := (@current_degree_transport R h2 N setT hU
  n (n + 0)%N (esym (addn0 n))).

(** Source for [subgraph_projection_top_covector]: the top pullback
    identity of Federer 4.5.8, p. 482, with its empty-product case
    from 1.4.1, p. 17. Supporting lemma for 4.5.9 (6). *)
Local Lemma subgraph_projection_top_covector (a : AZ) :
  A_m_dual (hom_as_linear p) a =
    (@MultivectorDual.evaluation R Z n (@normal_top_unit_vector R n) a)
      *: lower.
Proof.
case: n a => [|m] a; last exact: (@normal_top_pullback_top R h2 m a).
pose p0 := @normal_top_projection R 0%N.
have hPull : A_m_dual (hom_as_linear p0) a =
    @zero_form R (R_n R 1%N) R^o (zero_form_value a).
  by rewrite -{1}(zero_form_valueK (A_m_dual (hom_as_linear p0) a))
    current_pullback_zero_coefficient.
rewrite /p0 in hPull.
rewrite hPull /normal_top_lower_covector /omega_lambda
  original_one_forms_wedge_empty MultivectorDual.laws
  /normal_top_unit_vector current_empty_frame_scalar_unit
  current_scalar_multivector_unit_pairing.
apply: form_ext => t.
rewrite form_scaleE !zero_formE.
change (zero_form_value a = zero_form_value a * 1).
by rewrite mulr1.
Qed.

(** Source for [subgraph_projection_scalar_contraction_action]: the
    compact scalar test and its contracted top form have the same
    action by 4.1.7, pp. 355–356, for the two tests in Federer
    4.5.9 (6), pp. 488–489. *)
Local Lemma subgraph_projection_scalar_contraction_action
    (phi : DZ) (S : C n) j (F : E n) (psi : D n) :
  (forall y, tv n psi y = (b j y * coef phi (p y)) *: ev n F y) ->
  cv 0%N (con F (cast S)) (subgraph_projection_scalar_test phi j) =
    cv n S psi.
Proof.
move=> hPsi.
rewrite current_contraction_evaluation current_degree_reverse_evaluation.
congr (cv n S _).
apply: (smooth_test_values_extensional (hE n)) => y hy.
change (tv n (@current_test_degree_transport R h2 N setT hU
    (n + 0)%N n (addn0 n)
    (@current_test_form_product R h2 N n 0%N setT hU F
      (subgraph_projection_scalar_test phi j))) y = tv n psi y).
rewrite current_test_degree_transport_values current_test_form_product_values
  // subgraph_projection_scalar_test_value hPsi.
exact: (@current_form_wedge_zero_scalar R h2 X n (ev n F y)
  (b j y * coef phi (p y))).
Qed.

(** Source for [subgraph_projection_scalar_top_test_actions]: both
    weighted top test actions of Federer 4.5.9 (6), pp. 488–489, equal
    the actions on the compact scalar test of the two lower-coordinate
    contractions. The second contraction includes the height as in
    4.5.8, p. 481. *)
Lemma subgraph_projection_scalar_top_test_actions (phi : DZ) (S : C n) j :
  cv 0%N (con const (cast S)) (subgraph_projection_scalar_test phi j) =
    cv n S (@subgraph_beta_top_test R h2 n phi j) /\
  cv 0%N (@normal_top_lower_current R h2 n S)
    (subgraph_projection_scalar_test phi j) =
    cv n S (@subgraph_beta_height_top_test R h2 n phi j).
Proof.
have hPull y : A_m_dual (hom_as_linear p) (tvZ phi (p y)) =
    coef phi (p y) *: lower.
  exact: (subgraph_projection_top_covector (tvZ phi (p y))).
split; apply: subgraph_projection_scalar_contraction_action => y.
- rewrite (@subgraph_beta_top_test_values R h2 n phi j y).1 hPull.
  by rewrite current_constant_form_values // scalerA.
- rewrite (@subgraph_beta_top_test_values R h2 n phi j y).2 hPull.
  by rewrite normal_top_lower_form_value !scalerA
    (mulrAC (b j y) (Y y) (coef phi (p y))).
Qed.

End SubgraphCutoffScalarProjection.
