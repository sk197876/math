(** Federer (1969), 4.1.1, p. 346, 4.1.7, p. 357, and
    4.2.26, p. 432. Local invariance under small translations
    forces the ordinary top-dimensional constancy. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness FiniteCoordinates EuclideanCoordinateMetric
  AlternatingForms CurrentSpaces CurrentCoefficientNorms
  CurrentSupportGeometry CurrentSupportAgreement CurrentTranslations
  CurrentDirectionalDerivative CurrentOpenConstantDensity
  DistributionQuotientFormula NormedCurveDerivativeUP TopCurrentConstancy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuSubmanifoldTranslationConstancy.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull n).
Local Notation DT := (@current_test_space R h2 n Full hFull n).
Local Notation E := (@current_smooth_space R h2 n Full hFull n).
Local Notation ev := (@current_smooth_value R h2 n Full hFull n).
Local Notation hE := (@current_smooth_space_laws R h2 n Full hFull n).
Local Notation D := (@current_smooth_derivatives R h2 n Full hFull n).
Local Notation hD := (@current_smooth_derivative_laws R h2 n Full hFull n).
Local Notation Y := (A_m X R^o n).
Local Notation NY := (@current_form_comass R h2 n n).
Local Notation hNY := (@current_form_comass_real_norm R h2 n n).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation cv := (@current_value R h2 n Full hFull n).
Local Notation spt := (@current_support R h2 n Full hFull n).
Local Notation tspt := (@current_test_support R h2 n n Full hFull).
Local Notation tau v := (@current_translation_test R h2 n n v).
Local Notation dv v := (@current_directional_derivative R h2 n n
  Full hFull v).
Local Notation dtest v := (@current_test_directional_derivative R h2 n n
  Full hFull v).
Local Notation Fundamental :=
  (@euclidean_fundamental_current_open R h2 n Full hFull).

(** Source for [nu_submanifold_translation_derivative_zero]: the
    translated test quotient of Federer 4.1.1, p. 346, vanishes
    when the test action is locally translation invariant. *)
Local Lemma nu_submanifold_translation_derivative_zero (T : C) (psi : DT)
    (v : X) (delta : R) :
  0 < delta ->
  (forall t : R, `|t| < delta -> cv T (tau (t *: v) psi) = cv T psi) ->
  cv (dv v T) psi = 0.
Proof.
move=> hDelta hInv.
pose q t := t^-1 * (cv T (tau (t *: v) psi) - cv T psi).
have hQ := @distribution_difference_quotient_formula R X Y NX NY hNX hNY
  n (@coordinate_basis R n) (@coordinate_basisP R n) E ev hE D hD v T psi.
change (punctured_norm_limit NS q (cv T (dtest v psi))) in hQ.
have hZero : punctured_norm_limit NS q 0.
  move=> e he; exists delta; split; first exact hDelta.
  move=> t /andP [_ ht].
  by rewrite /q (hInv t ht) subrr mulr0 subrr normr0.
have eDeriv := @punctured_norm_limit_unique R R^o NS
  (@scalar_absolute_value_norm R) q (cv T (dtest v psi)) 0 hQ hZero.
by rewrite current_directional_derivative_evaluation eDeriv oppr0.
Qed.

(** Source for [nu_submanifold_translation_constancy]: the top
    constancy conclusion of Federer 4.1.7, p. 357, follows from
    the local translations available on p. 432. *)
Theorem nu_submanifold_translation_constancy (T : C) (A : set XT)
    (delta : R) :
  open A -> connected A -> 0 < delta ->
  (forall (psi : DT) (v : X), tspt psi `<=` A -> NX v < delta ->
    cv T (tau v psi) = cv T psi) ->
  exists c : R, spt (T - c *: Fundamental) `<=` (Full `&` ~` A).
Proof.
move=> hOpen hConn hDelta hInv.
apply: (@top_current_constancy_from_derivative_support R h2 n Full hFull
  T A hOpen hConn (subsetT _)) => i.
pose v := @coordinate_basis R n i.
rewrite -[dv v T]subr0.
apply: (@current_support_difference_agreement R h2 n n Full hFull
  (dv v T) 0 A hOpen) => psi hPsi.
rewrite linear0.
apply: (@nu_submanifold_translation_derivative_zero T psi v delta hDelta).
move=> t ht; apply: (hInv psi (t *: v) hPsi).
by rewrite inner_normZ /v euclidean_coordinate_unit_norm mulr1.
Qed.
End NuSubmanifoldTranslationConstancy.
