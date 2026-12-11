(** Federer (1969), 4.5.8, p. 482: "We also see from 4.3.2 (1) that,
    for phi in D^n(R^n), T(phi) = [S restricted p^# phi](Y_{n+1})".
    For the test 0-forms beta_r = b_r Y_{n+1} (f_phi o p) and
    g_r = b_r (f_phi o p)^2 of NormalTopDensityTests.v, the contraction
    of S restricted beta_r by the smooth form p^# phi equals
    (S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1}) restricted g_r, since
    p^# phi = (f_phi o p) DY_1 ^ ... ^ DY_n (1.4.5; 4.1.7, pp. 355-356).
    Supplied proof detail for 4.5.8, n = d + 1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLinear NormDifferentialDirectional NormSourceChart
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms AlternatingZero AlternatingSum
  AlternatingProduct Bilinear ScalarCoefficients ZeroFormScalarProduct
  CurrentScalarFormProduct OneFormIdentification OneFormLinear
  EuclideanCoordinateForms ExteriorDifferentialUP ExteriorDerivativeUP
  ExteriorDerivativeZeroDegree LinearSubspaceRepresentationUP
  CurrentCoefficientNorms CurrentDomain CurrentSpaces SmoothFunctionSpaceUP
  SmoothFunctionSpaceLaws SmoothTestSpaces SmoothTestEvaluation
  CurrentZeroCovectorMaps SmoothCurrentFormProduct
  SmoothCurrentExteriorDerivative SmoothCurrentExteriorLeibniz
  CurrentTestFormProduct CurrentTestExteriorDerivative CurrentContraction
  CurrentBoundary CurrentDegreeTransport
  NormalTopCutoff NormalTopSlab NormalTopSlabForm NormalTopForms
  NormalTopStatement NormalTopCoefficient NormalTopPullbackField
  NormalTopBoundaryValue NormalTopPullbackForm NormalTopCutoffDerivative
  NormalTopCutoffTests NormalTopCutoffLifts SmoothFormPullbackUP
  SmoothFormPullbackSealed NormOpenDomainLaws NormDifferentialLinear
  NormFiniteLinearBound FiniteCoordinates CurrentEvaluation
  NormalTopDensityTests.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopDensityContraction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation NA := (fun t : R^o => `|t|).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation E m := (@current_smooth_space R h2 (n + 1) setT hU m).
Local Notation ev m := (@current_smooth_value R h2 (n + 1) setT hU m).
Local Notation hE m := (@current_smooth_space_laws R h2 (n + 1) setT hU m).
Local Notation DTX m := (@current_test_space R h2 (n + 1) setT hU m).
Local Notation ctv m := (@current_test_value R h2 (n + 1) setT hU m).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation actionX m := (@current_value R h2 (n + 1) setT hU m).
Local Notation N0 := (@current_form_comass R h2 (n + 1) 0).
Local Notation hN0 := (@current_form_comass_real_norm R h2 (n + 1) 0).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation DTZ m := (@current_test_space R h2 n setT hV m).
Local Notation dX m := (@smooth_current_exterior_derivative R h2 (n + 1) m
  setT hU).
Local Notation Y := (@normal_top_height R n).
Local Notation Yf := (@normal_top_height_form R h2 n).
Local Notation lastF := (@normal_top_last_form R h2 n).
Local Notation last := (@normal_top_last_covector R n).
Local Notation pt x := (exist _ x (in_setT x) : UT).
Local Notation Pt k q := (@current_test_form_product R h2 (n + 1) k q setT hU).
Local Notation prod k q := (@smooth_current_form_product R h2 (n + 1) k q
  setT hU).
Local Notation dT m := (@current_test_exterior_derivative R h2 (n + 1) m
  setT hU).
Local Notation Tt := (@current_test_degree_transport R h2 (n + 1) setT hU
  (n + 0) n (addn0 n)).
Local Notation lowerF := (@normal_top_lower_form R h2 n).
Local Notation incl m := (smooth_test_inclusion (hE m)).
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : Z => True).
Local Notation hFull := (fun (y : Z) (_ : True) => norm_full_domain_interior
  NZ y).
Local Notation DY := (@current_test_space R h2 n Full hFull n).
Local Notation tvalY := (@current_test_value R h2 n Full hFull n).
Local Notation tval := (@current_test_value R h2 n setT hV n).
Local Notation p := (@normal_top_projection R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation hpc := (@normal_top_projection_class R d).
Local Notation pullY := (@SmoothFormPullback.operator R h2 (n + 1) n n setT
  Full hU hFull p (fun (x : X) (_ : setT x) => I) hpc).
Local Notation pullYL := (@SmoothFormPullback.laws R h2 (n + 1) n n setT
  Full hU hFull p (fun (x : X) (_ : setT x) => I) hpc).
Local Notation contract0 m beta T :=
  (@current_contraction R h2 (n + 1) 0 m setT hU (incl 0 beta) T).
Local Notation beta phi r := (@normal_top_density_test R h2 d phi r).
Local Notation gw phi r := (@normal_top_density_weight R h2 d phi r).

(** Source for [normal_top_density_pullback_value]: (p^# phi)(x) =
    f_phi(p x) DY_1 ^ ... ^ DY_n for phi in D^n(R^n), Federer 4.5.8,
    p. 482 (4.1.6, p. 354; 1.4.5).  Supplied proof detail. *)
Lemma normal_top_density_pullback_value (phi : DTZ n) (phi' : DY) x :
  (forall y, tvalY phi' y = tval phi y) ->
  @current_smooth_value R h2 (n + 1) setT hU n
    (pullY (smooth_test_inclusion
      (@current_smooth_space_laws R h2 n Full hFull n) phi')) x =
    coef phi (p x) *: @normal_top_lower_covector R h2 n.
Proof.
move=> hphi.
rewrite (smooth_form_pullback_values pullYL (x := x) _ I
  (norm_differential_linear hNX hNZ (hU I)
    (norm_finite_linear_bounded hNX hNZ (@coordinate_basisP R (n + 1)) p))).
have -> : @current_smooth_value R h2 n Full hFull n (smooth_test_inclusion
    (@current_smooth_space_laws R h2 n Full hFull n) phi') (p x) =
    tval phi (p x) by exact: hphi.
by rewrite normal_top_pullback_top.
Qed.

(** Source for [normal_top_density_contraction]: (S restricted beta_r)
    restricted p^# phi = (S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1})
    restricted g_r, Federer 4.5.8, p. 482 (4.1.7, pp. 355-356: both
    sides evaluate S on the form b_r Y_{n+1} (f_phi o p)^2 f
    DY_1 ^ ... ^ DY_n at f in D^0(R^{n+1})).  Supplied proof detail. *)
Lemma normal_top_density_contraction (S : C n) (phi : DTZ n) (phi' : DY) r :
  (forall y, tvalY phi' y = tval phi y) ->
  @current_contraction R h2 (n + 1) n 0 setT hU
    (pullY (smooth_test_inclusion
      (@current_smooth_space_laws R h2 n Full hFull n) phi'))
    (@current_degree_transport R h2 (n + 1) setT hU (0 + n) (n + 0)
      (addnC 0 n) (contract0 n (beta phi r) S)) =
  contract0 0 (gw phi r) (normal_top_lower_current S).
Proof.
move=> hphi.
apply: (@current_values_extensional R h2 (n + 1) 0 setT hU) => f.
rewrite /normal_top_lower_current !current_contraction_evaluation.
rewrite !current_degree_transport_evaluation current_contraction_evaluation.
congr (actionX n S _).
have hc m (g : DTX m) y : ctv m g y = ev m (incl m g) y by [].
have hv := @normal_top_density_test_values R h2 d phi r.
apply: (subspace_representation_injective
  (smooth_test_space_laws (hE (0 + n)))).
apply: (smooth_function_extensional (hE (0 + n))) => x _.
rewrite -!hc current_test_degree_transport_values.
rewrite !current_test_form_product_values //.
rewrite current_test_degree_transport_values.
rewrite !current_test_form_product_values //.
rewrite [ev 0 (incl 0 (beta phi r)) x](proj1 (hv (pt x))).
rewrite [ev 0 (incl 0 (gw phi r)) x](proj2 (hv (pt x))).
rewrite (normal_top_density_pullback_value x hphi).
rewrite normal_top_lower_form_value.
rewrite -[ctv 0 f x]current_zero_form_coefficient_inverse.
have -> : esym (addnC 0 n) = addn0 n by exact: eq_irrelevance.
have -> : esym (esym (addn0 n)) = addn0 n by exact: eq_irrelevance.
have hw (a : A_m X R^o n) (t : R) : ExteriorHomogeneousProducts.form_reindex
    (addn0 n) (form_wedge h2 (@scalar_bilinear R) a (zf t)) = t *: a.
  exact: current_form_wedge_zero_scalar.
have hz (b t : R) : b *: zf t = zf (b * t).
  by rewrite -linearZ.
rewrite hw (@normal_top_zero_wedge R h2 d 0) hz hw normal_top_zero_wedge.
rewrite !scalerA; congr (_ *: _); ring.
Qed.

End NormalTopDensityContraction.
