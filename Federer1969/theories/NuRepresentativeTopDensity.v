(** Federer (1969), 4.2.26, p. 430. A top-dimensional rectifiable
    current has a measurable integer density with respect to the
    Euclidean top orientation. Use 4.1.28 in positive dimension and
    the integral polyhedral point action of 4.1.24 in dimension zero. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import BoundedHom Hom HomogeneousHom Bilinear RealNormUP
  NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates FiniteExteriorPowers ExteriorGrading GradedComponents
  ExteriorAlgebra ExteriorPowers AlternatingSum AlternatingForms
  AlternatingZero AlternatingPairing
  CurrentZeroCovectorMaps CurrentInteriorPairing
  CurrentSpaces CurrentPointEvaluation CurrentSupportGeometry
  CurrentCoefficientNorms EuclideanTopScalarCoordinate EuclideanTopCurrentMass
  CurrentSimpleVectorEuclideanNorm
  CurrentDirac DiracCurrentBounds CurrentTestValueLaws
  IntegralCurrentClassesUP RectifiableCurrentBasic RectifiableZeroPolyhedral
  IntegralPolyhedralZeroPointAction FiniteIntegerPointActionUP
  RectifiableIntegerTangentEquivalence IntegerTangentDensityMassData
  SmoothCompactSet
  HausdorffMeasure EuclideanLebesgueDimensions EuclideanHausdorffLebesgue
  PointMassIntegral RealMetricBackground NormMetricScaleContinuity
  MeasurableFunctionUP MeasurableTotalBasic BorelFunctionBasic
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureLpMembershipUP MeasurableNormedFunctionUP
  MeasureIntegralGraphEquivalence
  MeasureStepIntegralIdentification
  PartialFunctionUP PartialFunctionBasic
  SummableRealFunctionUP VitaliNonmeasurableSet
  NormalTopCoefficient SubgraphCurrentStatement SubgraphCurrentDetermined
  SubgraphSmoothingFunction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuRepresentativeTopDensity.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation Z n := (R_n R n).
Local Notation hV n := (@normal_top_base_interior R n).
Local Notation hNZ n := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation C n := (@current_space R h2 n setT (hV n) n).
Local Notation Rect n := (@is_rectifiable_current R h2 n setT (hV n) n).
Local Notation Leb n := (@euclidean_lebesgue_measure R n).
Local Notation coef n := (@normal_top_coefficient R h2 n).
Local Notation top n := (@normal_top_unit_vector R n).
Local Notation cv n := (@current_value R h2 n setT (hV n) n).
Local Notation tv n := (@current_test_value R h2 n setT (hV n) n).
Local Notation carrier n := (smooth_compact_set (hNZ n) setT).

(** Source for [nu_top_integer_scalar_action]: the function
    representing T on p. 430 of Federer 4.2.26 is L^n measurable,
    has integer values almost everywhere and carries the original
    test integrals of 4.1.7, p. 356. *)
Definition nu_top_integer_scalar_action n (T : C n) (f : Z n -> R) :=
  [ /\ is_measure_measurable_function (Leb n) (real_total_integrand f),
      @subgraph_current_restriction R h2 n T f &
      measure_almost_everywhere (Leb n) [set x | @real_integers R (f x)]].

(** Source for [nu_top_zero_test_coefficient]: on the singleton
    R^0 in Federer 4.2.26, p. 430, the unit top coefficient is
    the function value of the degree-zero test, by 4.1.6, p. 351. *)
Local Lemma nu_top_zero_test_coefficient
    (phi : @current_test_space R h2 0 setT (hV 0) 0) :
  coef 0 phi 0 = zero_form_value (tv 0 phi 0).
Proof.
rewrite subgraph_current_coefficient_pairing /normal_top_unit_vector.
change (form_include (tv 0 phi 0)
  (component_val (e_lambda (@coordinate_basis R 0) (ord_tuple 0))) =
  zero_form_value (tv 0 phi 0)).
rewrite (tuple0 (ord_tuple 0)) e_lambdaE exterior_word_nil.
exact: current_zero_covector_unit_value.
Qed.

(** Source for [nu_top_zero_integer_density]: R^0 contains the
    original point current, and 4.1.24, p. 381, gives the integer
    coefficient of a rectifiable 0-current on it. This is the
    zero-dimensional case of the top argument of 4.2.26, p. 430. *)
Local Lemma nu_top_zero_integer_density (T : C 0) :
  Rect 0 T ->
  exists (f : Z 0 -> R) (K : carrier 0),
    nu_top_integer_scalar_action T f /\
    (forall x, ~ smooth_compact_carrier K x -> f x = 0).
Proof.
move=> [K hK].
have hPoly := (@rectifiable_zero_polyhedral_iff R h2 0 setT (hV 0) K T).1 hK.
have [H [_ hAction]] :=
  @integral_polyhedral_zero_finite_integer_point_action R h2 0
    setT (hV 0) K T hPoly.
have [gamma hGamma] := @dirac_current_unit_test R h2 0 setT (hV 0) 0 I.
have hUnit : zero_form_value (tv 0 gamma 0) = 1.
  by move: hGamma; rewrite dirac_current_evaluation.
pose r := cv 0 T gamma.
have hInteger : @real_integers R r.
  apply: (finite_integer_point_action_integrality (phi := gamma) hAction).
  move=> x _; rewrite (@coordinate_zero R x) hUnit.
  by exists 1%Z; rewrite mulr1z.
pose B := @smooth_compact_singleton R (Z 0)
  (inner_norm (@euclidean_inner_productP R 0)) (hNZ 0) setT 0 I.
exists (fun _ => r), B; split.
- split.
  + exact: (@point_mass_real_integral R (Z 0) 0 (fun _ => r)).1.
  + move=> phi.
    have hi := @point_mass_real_integral R (Z 0) 0
      (fun x => coef 0 phi x * r).
    have e : cv 0 T phi = coef 0 phi 0 * r.
      pose c := coef 0 phi 0.
      have hEval := finite_integer_point_action_locality (phi := phi)
        (psi := c *: gamma) hAction.
      rewrite hEval; last first.
        move=> x _; rewrite (@coordinate_zero R x) current_test_scale_value.
        rewrite -nu_top_zero_test_coefficient /zero_form_value form_scaleE.
        move: hUnit; rewrite /zero_form_value => ->.
        change (c = c * 1).
        by rewrite mulr1.
      change ((hom_as_linear (cv 0 T)) (c *: gamma) =
        c * (hom_as_linear (cv 0 T)) gamma).
      exact: linearZ.
    by rewrite e.
  + apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R 0)
      _ (measure_almost_everywhere_true (euclidean_lebesgue_is_measure R 0))).
    by move=> x _; exact: hInteger.
- move=> x hx; exfalso; apply: hx.
  exact: (@coordinate_zero R x).
Qed.

(** Source for [nu_top_positive_integer_density]: apply (1) iff
    (4) of Federer 4.1.28, p. 384, to the rectifiable top current
    on p. 430 of 4.2.26. The order and normalization of the whole
    Euclidean top vector convert the arbitrary integer field to
    its signed scalar density. *)
Local Lemma nu_top_positive_integer_density d (T : C d.+1) :
  Rect d.+1 T ->
  exists (f : Z d.+1 -> R) (K : carrier d.+1),
    nu_top_integer_scalar_action T f /\
    (forall x, ~ smooth_compact_carrier K x -> f x = 0).
Proof.
move=> [K hK].
pose n := d.+1.
pose VN := @current_vector_mass R h2 n n.
pose hVN := @current_vector_mass_real_norm R h2 n n.
pose VM := real_norm_metric_space hVN.
pose coord := @euclidean_top_scalar_coordinate R h2 n.
have hRect : Rect n T by exists K.
have hSupp := rectifiable_current_support hK.
have hCompact := current_support_compact_bound hSupp.
have hCharacter :=
  (@rectifiable_integer_tangent_equivalence R h2 n n setT (hV n)
    T (ltn0Sn d) hCompact).1 hRect.
have [B [g [_ [_ [hSupport [hOff [hLp [_ [_ [hAction hGeometry]]]]]]]]]] :=
  @integer_tangent_density_mass_data R h2 n n setT (hV n) T hCharacter.
have eHL : @hausdorff_measure R
    (inner_metric_space (@euclidean_inner_productP R n)) n = Leb n.
  apply: funext=> A.
  exact: (@euclidean_hausdorff_spherical_lebesgue R n A).1.
rewrite eHL in hLp hAction hGeometry.
pose f := fun x : Z n => coord (g x).
have hm := euclidean_lebesgue_is_measure R n.
have hContinuous : continuous (fun v : VM => (coord v : real_line_metric R)).
  apply: (@metric_fixed_lipschitz_continuous R VM (real_line_metric R)
    _ 1 ler01) => v w.
  rewrite real_line_metric_distanceE real_norm_metric_distanceE mul1r.
  change (is_true (`|coord v - coord w| <= VN (v - w))).
  by rewrite -(linB (hom_linear coord)) /coord /VN
    -euclidean_top_scalar_mass.
have hScalar := @measurable_total_borel_postcomposition R (Z n) VM
  (real_line_metric R) (Leb n) hm (fun x => (g x : VM))
  (fun v => (coord v : real_line_metric R)) hLp.2.1.1
  (continuous_borel_function hContinuous).
have hMeas : is_measure_measurable_function (Leb n) (real_total_integrand f).
  exact: (@measurable_partial_real_embedding R (Z n) (Leb n) hm
    (partial_function_total (fun x => (f x : real_line_metric R))) hScalar).
have eG : g = (fun x => f x *: top n).
  apply: funext=> x.
  exact: (@euclidean_top_scalar_reconstruction R h2 n (g x)).
have hT : @subgraph_current_restriction R h2 n T f.
  apply/subgraph_restriction_density_action.
  by rewrite -eG.
have hfOff x : ~ B x -> f x = 0.
  by move=> hx; rewrite /f (hOff x hx) (lin0 (hom_linear coord)).
have hInteger : measure_almost_everywhere (Leb n)
    [set x | @real_integers R (f x)].
  apply: (measure_null_subset hm _ hGeometry) => x hNot.
  have hxB : B x.
    apply: contrapT => hx; apply: hNot.
    change (@real_integers R (f x)).
    rewrite (hfOff x hx); by exists 0%Z; rewrite mulr0z.
  split; first exact: hxB.
  move=> [q [_ [_ [hQ _]]]]; apply: hNot.
  apply: (@euclidean_top_scalar_integer R h2 n (g x) q).
  by rewrite (@current_top_vector_euclidean_norm R h2 n (g x)).
exists f, K; split.
- by split.
- move=> x hx; apply: hfOff=> hBx.
  exact: hx (hSupp x (hSupport x hBx)).
Qed.

(** Source for [nu_top_integer_density]: the scalar representation
    needed for every top-dimensional rectifiable T and Q in
    Federer 4.2.26, p. 430. It retains the whole initial domain,
    integer density and a compact carrier in all dimensions. *)
Theorem nu_top_integer_density n (T : C n) :
  Rect n T ->
  exists (f : Z n -> R) (K : carrier n),
    nu_top_integer_scalar_action T f /\
    (forall x, ~ smooth_compact_carrier K x -> f x = 0).
Proof.
case: n T=> [|d] T hT; first exact: nu_top_zero_integer_density hT.
exact: nu_top_positive_integer_density hT.
Qed.
End NuRepresentativeTopDensity.
