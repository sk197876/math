(** Federer (1969), 4.5.8, pp. 481-482: the finite cutoff identity of
    the boundary formula.  For n = d + 1, S in D_n(R^{n+1}),
    psi in D^{n-1}(R^n) and the test forms theta_j, omega_j, g_j of
    NormalTopCutoffLifts.v,
      [S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1}](g_j)
        = [(dS) restricted Y_{n+1}](theta_j)
          - [S restricted DY_{n+1}](theta_j)
          - [S restricted DY_{n+1}](omega_j).
    This is the identity behind "dS_j = (dS) restricted (beta_j o
    Y_{n+1}) - S restricted (beta_j' o Y_{n+1}) DY_{n+1}" and
    "dT_j = p_#[(dS_j) restricted Y_{n+1} - S_j restricted DY_{n+1}]"
    (p. 481), evaluated on psi.  It follows from d(Y_{n+1} theta_j) =
    DY_{n+1} ^ theta_j + Y_{n+1} DY_{n+1} ^ omega_j / Y_{n+1} +
    Y_{n+1} b_j p^# d psi (Leibniz rule, 4.1.6) and p^# d psi =
    f_{d psi} o p DY_1 ^ ... ^ DY_n.  Supplied proof detail. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology lra.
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
  NormalTopCutoffTests NormalTopCutoffLifts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section NormalTopCutoffIdentity.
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

(** Source for [normal_top_height_form_derivative]: d Y_{n+1} =
    DY_{n+1}, Federer 4.5.8, p. 481 (4.1.6, p. 352, in degree 0).
    Supporting lemma. *)
Lemma normal_top_height_form_derivative x : ev 1 (dX 0 Yf) x = last.
Proof.
have [D [hD hExt]] := @smooth_current_exterior_derivative_actual R h2
  (n + 1) 0 setT hU Yf x I.
have hf : ev 0 Yf = (fun y => zf (Y y)).
  by apply: funext => y; exact: normal_top_height_form_value.
rewrite hf in hD.
have hY := norm_differential_linear hNX hNA (hU (x := x) I)
  (@normal_top_height_bounded R n).
have hz := norm_differential_linear_postcompose hNX hNA hN0 hY
  (@current_scalar_zero_form_bounded R h2 (n + 1)).
have hDz := norm_differential_unique hNX hN0 hD hz.
apply: (exterior_differential_value_unique hExt).
have -> : D = hom_comp (hom_of_linear (@zero_form R X R^o)) Y.
  by rewrite hDz; apply: hom_ext.
have -> : last = one_form Y.
  apply: one_hom_injective; apply: hom_ext => w.
  rewrite !one_homE one_formE /normal_top_last_covector.
  rewrite /euclidean_coordinate_form one_formE /=.
  exact: (esym (normal_top_height_value w)).
exact: exterior_differential_zero_value.
Qed.

Local Notation Pt k q := (@current_test_form_product R h2 (n + 1) k q setT hU).
Local Notation prod k q := (@smooth_current_form_product R h2 (n + 1) k q
  setT hU).
Local Notation dT m := (@current_test_exterior_derivative R h2 (n + 1) m
  setT hU).
Local Notation Tt := (@current_test_degree_transport R h2 (n + 1) setT hU
  (n + 0) n (addn0 n)).
Local Notation lowerF := (@normal_top_lower_form R h2 n).
Local Notation incl m := (smooth_test_inclusion (hE m)).
Local Notation fi := (@form_include R X R^o _).
Local Notation aw := (alternating_wedge h2 (@scalar_bilinear R)).

Variable psi : DTZ d.
Local Notation theta j := (@normal_top_theta R h2 d psi j).
Local Notation omega j := (@normal_top_omega R h2 d psi j).
Local Notation gt j := (@normal_top_lower_test R h2 d psi j).
Local Notation Psi := (@normal_top_pullback_form R h2 d psi).

(** Source for [normal_top_cutoff_test_identity]: the test-form identity
    d(Y_{n+1} ^ theta_j) = DY_{n+1} ^ theta_j + DY_{n+1} ^ omega_j +
    (DY_1 ^ ... ^ DY_n ^ Y_{n+1}) ^ g_j in D^n(R^{n+1}), Federer 4.5.8,
    pp. 481-482 (Leibniz rule of 4.1.6, p. 352; d Y_{n+1} = DY_{n+1};
    d b_j = beta_{j+1}'(Y_{n+1}) DY_{n+1}; p^# d psi =
    f_{d psi} o p DY_1 ^ ... ^ DY_n).  Supplied proof detail. *)
Lemma normal_top_cutoff_test_identity j :
  (dT d (Pt 0 d Yf (theta j)) : DTX n) =
    Pt 1 d lastF (theta j) + Pt 1 d lastF (omega j) + Tt (Pt n 0 lowerF (gt j)).
Proof.
have hc m (f : DTX m) y : ctv m f y = ev m (incl m f) y by [].
have hp k q (a : E k) (b : E q) y : ev (k + q) (prod k q a b) y =
    form_wedge h2 (@scalar_bilinear R) (ev k a y) (ev q b y).
  exact: (@smooth_current_form_product_values R h2 (n + 1) k q setT hU
    a b y I).
have hL k q (a : E k) (b : E q) y := @smooth_current_exterior_leibniz_values
  R h2 (n + 1) k q setT hU a b y I.
have hL0 q (a : E 0) (b : E q) y : ev q.+1 (dX q (prod 0 q a b)) y =
    form_wedge h2 (@scalar_bilinear R) (ev 1 (dX 0 a) y) (ev q b y) +
    form_wedge h2 (@scalar_bilinear R) (ev 0 a y) (ev q.+1 (dX q b) y).
  apply: (can_inj (@form_includeK R X R^o q.+1)).
  rewrite (hL 0 q) expr0 scale1r.
  rewrite -(@form_wedge_include R h2 X R^o _ (@scalar_bilinear R) 1 q).
  rewrite -(@form_wedge_include R h2 X R^o _ (@scalar_bilinear R) 0 q.+1).
  by move: (@form_include_linear R X R^o q.+1 1
    (form_wedge h2 (@scalar_bilinear R) (ev 1 (dX 0 a) y) (ev q b y))
    (form_wedge h2 (@scalar_bilinear R) (ev 0 a y) (ev q.+1 (dX q b) y)));
    rewrite !scale1r.
apply: (subspace_representation_injective (smooth_test_space_laws (hE n))).
apply: (smooth_function_extensional (hE n)) => x _.
rewrite !linearD !(smooth_function_add_value (hE n)) -!hc.
rewrite current_test_degree_transport_values.
rewrite !current_test_form_product_values //.
rewrite !hc current_test_exterior_derivative_inclusion.
rewrite (@current_test_form_product_inclusion R h2 (n + 1) 0 d setT hU Yf).
rewrite !(@current_test_form_product_inclusion R h2 (n + 1) 1 d setT hU lastF).
rewrite /normal_top_theta /normal_top_omega /normal_top_lower_test.
rewrite !(projT2 (cid (@normal_top_theta_exists R h2 d psi j))).
rewrite (projT2 (cid (@normal_top_omega_exists R h2 d psi j))).
rewrite (projT2 (cid (@normal_top_lower_test_exists R h2 d psi j))).
have [v [_ hdb hdir]] := @normal_top_cutoff_derivative R h2 n j x.
have hG := projT2 (cid (@normal_top_coefficient_form_exists R h2 d psi)).
rewrite (hL0 d) (hL0 d).
rewrite normal_top_height_form_derivative hdb normal_top_height_form_value.
rewrite normal_top_cutoff_form_value.
rewrite (normal_top_pullback_form_derivative psi (pt x)).
rewrite !(hp 1 d) !(hp 0 d) !(hp 0 0) hdir normal_top_lower_form_value.
rewrite /normal_top_coefficient_form hG normal_top_height_form_value.
rewrite !normal_top_cutoff_form_value.
rewrite (normal_top_pullback_form_value psi (pt x)).
rewrite !normal_top_last_form_value !normal_top_zero_wedge.
set F := normal_top_pullback_field psi (pt x).
set f := normal_top_coefficient _ _.
have hz (b c : R) : b *: zf c = zf (b * c) by rewrite -linearZ.
rewrite (hz (normal_top_slab_cutoff j.+1 x) f).
rewrite (@current_form_wedge_zero_scalar R h2 X n
  (Y x *: @normal_top_lower_covector R h2 n)).
rewrite (hz (Y x) v) normal_top_zero_wedge.
rewrite (bilZl (@form_wedge_bilinear R h2 X R^o _ (@scalar_bilinear R) 1 d)).
rewrite !(bilZr (@form_wedge_bilinear R h2 X R^o _ (@scalar_bilinear R) 1 d)).
rewrite scalerDr !scalerA addrA; congr (_ + _ *: _).
by rewrite [RHS]mulrC mulrA.
Qed.

(** Source for [normal_top_cutoff_identity]: the finite identity
    [S restricted DY_1 ^ ... ^ DY_n ^ Y_{n+1}](g_j) =
    [(dS) restricted Y_{n+1}](theta_j) - [S restricted DY_{n+1}](theta_j)
    - [S restricted DY_{n+1}](omega_j), Federer 4.5.8, pp. 481-482
    (from "dS_j = (dS) restricted (beta_j o Y_{n+1}) - S restricted
    (beta_j' o Y_{n+1}) DY_{n+1}" and dT_j = p_#[(dS_j) restricted
    Y_{n+1} - S_j restricted DY_{n+1}], evaluated on psi; 4.1.7,
    pp. 355-356).  Supplied proof detail. *)
Lemma normal_top_cutoff_identity (S : C n) j :
  actionX 0 (normal_top_lower_current S) (gt j) =
    actionX d (normal_top_boundary_current S) (theta j) -
    actionX d (normal_top_last_current S) (theta j) -
    actionX d (normal_top_last_current S) (omega j).
Proof.
rewrite /normal_top_lower_current /normal_top_boundary_current.
rewrite /normal_top_last_current !current_contraction_evaluation.
rewrite current_boundary_evaluation current_degree_transport_evaluation.
have -> : esym (esym (addn0 n)) = addn0 n by exact: eq_irrelevance.
rewrite (normal_top_cutoff_test_identity j) !linearD.
lra.
Qed.

End NormalTopCutoffIdentity.
