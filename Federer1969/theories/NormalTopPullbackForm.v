(** Federer (1969), 4.5.8, p. 482: the smooth form p^# psi on R^{n+1}
    for a test (n-1)-form psi on R^n, n = d + 1, and its exterior
    derivative d(p^# psi) = p^# d psi = f_{d psi}(p x) DY_1 ^ ... ^ DY_n,
    where f_phi(y) = <e_1 ^ ... ^ e_n, phi(y)>.  The top-degree identity
    A^n(p)(a) = <e_1 ^ ... ^ e_n, a> DY_1 ^ ... ^ DY_n for a in A^n(R^n)
    follows from 1.4.5 and the naturality of the products of 1.4.2.
    Supplied proof details of the boundary formula of 4.5.8. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLinear NormFiniteLinearBound NormOpenDomainLaws NormRegularity
  NormRegularityOperations InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  AlternatingDual AlternatingPairing CurrentCoefficientNorms CurrentDomain
  CurrentSpaces
  LinearBasis FiniteCoordinates FiniteDualDimension ExteriorDeterminant
  CovectorProducts CovectorProductNaturality SimpleAdaptedBasis
  OneFormIdentification OneFormLinear OneFormProducts
  EuclideanCoordinateForms
  EuclideanScalarCoordinateMaps EuclideanBlockLinearMaps
  MultivectorDualUP MultivectorDualSealed SmoothTestSpaces
  SmoothFormPullbackUP SmoothFormPullbackSealed
  SmoothFormPullbackDifferential SmoothCurrentExteriorDerivative
  CurrentTestExteriorDerivative SmoothTestEvaluation
  DistributionVariationDomain
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopCoefficient
  NormalTopPullbackField.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopPullbackForm.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation EX m := (@current_smooth_space R h2 (n + 1) setT hU m).
Local Notation evX m := (@current_smooth_value R h2 (n + 1) setT hU m).
Local Notation EZ m := (@current_smooth_space R h2 n setT hV m).
Local Notation hEZ m := (@current_smooth_space_laws R h2 n setT hV m).
Local Notation DTZ m := (@current_test_space R h2 n setT hV m).
Local Notation dX m := (@smooth_current_exterior_derivative R h2 (n + 1) m
  setT hU).
Local Notation dtest := (@current_test_exterior_derivative R h2 n d setT hV).
Local Notation p := (@normal_top_projection R n).
Local Notation ed := (@MultivectorDual.evaluation R Z n).
Local Notation he := (@coordinate_basisP R n).

(** Source for [normal_top_dual_coordinate]: the dual basis of the
    standard basis of R^n consists of the coordinate functions, Federer
    1.4.5, p. 19, used for DY_i in 4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_dual_coordinate (i : 'I_n) (y : Z) :
  dual_basis he i y = y i.
Proof.
apply: (basis_linear_ext he (hom_as_linear (dual_basis he i))
  (hom_as_linear (@euclidean_scalar_coordinate_map R n i))) => k.
rewrite !hom_as_linearE dual_basisE /= ffunE.
by rewrite (eq_sym i k).
Qed.

(** Source for [normal_top_pullback_coordinate]: A^1(p) maps the dual
    coordinate form of R^n with index i to DY_i on R^{n+1}, Federer
    4.5.8, p. 481 (p^# of 4.1.6, p. 354).  Supporting lemma. *)
Lemma normal_top_pullback_coordinate (i : 'I_n) :
  A_m_dual (hom_as_linear p) (one_form (dual_basis he i)) =
    @euclidean_coordinate_form R (n + 1) (lshift 1 i).
Proof.
apply: one_hom_injective; apply: hom_ext => x.
rewrite !one_homE A_m_dualE.
have -> : map_tuple (hom_as_linear p) [tuple x] = [tuple p x]
  by apply: val_inj.
rewrite one_formE normal_top_dual_coordinate /euclidean_coordinate_form.
by rewrite one_formE /= !ffunE.
Qed.

(** Source for [normal_top_pullback_top]: for a in A^n(R^n),
    A^n(p)(a) = <e_1 ^ ... ^ e_n, a> DY_1 ^ ... ^ DY_n, the identity
    behind p^# d psi = f_{d psi} o p DY_1 ^ ... ^ DY_n in Federer 4.5.8,
    p. 482 (1.4.5, p. 19; naturality of 1.4.2).  Supplied proof
    detail. *)
Lemma normal_top_pullback_top (a : A_m Z R^o n) :
  A_m_dual (hom_as_linear p) a =
    ed (@normal_top_unit_vector R n) a *: @normal_top_lower_covector R h2 n.
Proof.
have ha := top_covector_expansion h2 he a.
rewrite [in LHS]ha.
rewrite linearZ /=.
rewrite MultivectorDual.laws /normal_top_unit_vector; congr (_ *: _).
rewrite omega_lambda_top_product one_forms_wedge_natural.
rewrite /normal_top_lower_covector /omega_lambda; congr one_forms_wedge.
apply: funext => i; rewrite normal_top_pullback_coordinate.
by rewrite tnth_map tnth_ord_tuple.
Qed.

(** Source for [normal_top_projection_class]: the linear map p is of
    class infinity, so that p^# acts on E(R^n) (4.1.6, p. 354), as
    used in Federer 4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_projection_class : norm_class_all_orders hNX hNZ setT p.
Proof.
move=> k; apply: norm_class_linear; first exact: hU.
exact: (norm_finite_linear_bounded hNX hNZ (@coordinate_basisP R (n + 1)) p).
Qed.

Local Notation pull m := (@SmoothFormPullback.operator R h2 (n + 1) n m
  setT setT hU hV p (fun x _ => I) normal_top_projection_class).
Local Notation pullL m := (@SmoothFormPullback.laws R h2 (n + 1) n m
  setT setT hU hV p (fun x _ => I) normal_top_projection_class).

(** Source for [normal_top_pullback_form]: the form p^# psi in
    E^{n-1}(R^{n+1}) for psi in D^{n-1}(R^n), Federer 4.5.8, p. 481
    (4.1.6, p. 354; 4.1.7, p. 359).  Definition. *)
Definition normal_top_pullback_form (psi : DTZ d) : EX d :=
  pull d (smooth_test_inclusion (hEZ d) psi).

(** Source for [normal_top_pullback_form_value]: (p^# psi)(x) =
    A^{n-1}(p)(psi(p(x))), Federer 4.5.8, p. 481 (4.1.6, p. 354).
    Supporting lemma. *)
Lemma normal_top_pullback_form_value (psi : DTZ d) (x : UT) :
  evX d (normal_top_pullback_form psi) (set_val x) =
    @normal_top_pullback_field R h2 n d psi x.
Proof.
rewrite /normal_top_pullback_form.
rewrite (smooth_form_pullback_values (pullL d) (x := set_val x) _ I
  (norm_differential_linear hNX hNZ (hU I)
    (norm_finite_linear_bounded hNX hNZ (@coordinate_basisP R (n + 1)) p))).
by [].
Qed.

(** Source for [normal_top_pullback_form_derivative]: d(p^# psi)(x) =
    (p^# d psi)(x) = f_{d psi}(p(x)) DY_1 ^ ... ^ DY_n, Federer 4.5.8,
    p. 482 (4.1.7, p. 359, and 1.4.5).  Supplied proof detail. *)
Lemma normal_top_pullback_form_derivative (psi : DTZ d) (x : UT) :
  evX n (dX d (normal_top_pullback_form psi)) (set_val x) =
    @normal_top_coefficient R h2 n (dtest psi) (p (set_val x)) *:
      @normal_top_lower_covector R h2 n.
Proof.
rewrite /normal_top_pullback_form smooth_form_pullback_exterior_commutes.
rewrite -current_test_exterior_derivative_inclusion.
rewrite (smooth_form_pullback_values (pullL n) (x := set_val x) _ I
  (norm_differential_linear hNX hNZ (hU I)
    (norm_finite_linear_bounded hNX hNZ (@coordinate_basisP R (n + 1)) p))).
by rewrite normal_top_pullback_top.
Qed.

End NormalTopPullbackForm.
