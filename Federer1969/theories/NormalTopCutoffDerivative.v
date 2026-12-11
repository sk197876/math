(** Federer (1969), 4.5.8, p. 481: the forms b_j = beta_j o Y_{n+1} in
    E^0(R^{n+1}) (indexed from j + 1, so that every index is positive)
    and their derivatives: d b_j = beta_j'(Y_{n+1}) DY_{n+1}, and the
    directional derivative D_{n+1} b_j = beta_j' o Y_{n+1} as a form in
    E^0(R^{n+1}), used for c_j = Y_{n+1} (beta_j' o Y_{n+1}) in
    "dS_j = (dS) restricted (beta_j o Y_{n+1}) - S restricted
    (beta_j' o Y_{n+1}) DY_{n+1}".  Supplied proof details. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  NormDifferentialLinear NormDifferentialDirectional NormSourceChart
  NormOpenDomainLaws ContinuousMultilinearUP NormClassHigherUP
  NormClassOneUP NormRegularity NormHigherCurveDerivativeUP
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  HilbertFormCompactness AlternatingForms AlternatingZero
  OneFormIdentification OneFormLinear EuclideanCoordinateForms
  EuclideanScalarCoordinateMaps CurrentCoefficientNorms
  ExteriorDifferentialUP ExteriorDerivativeUP ExteriorDerivativeZeroDegree
  SmoothFunctionSpaceUP SmoothFunctionDerivativesUP CurrentSpaces
  CurrentZeroCovectorMaps SmoothCurrentExteriorDerivative
  SmoothDirectionalDerivativeUP SmoothDirectionalDerivativeSealed
  SmoothDirectionalOrdinary
  FiniteCoordinates
  NormalTopCutoff NormalTopSlab NormalTopSlabForm NormalTopForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section NormalTopCutoffDerivative.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation NA := (fun t : R^o => `|t|).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation E m := (@current_smooth_space R h2 (n + 1) setT hU m).
Local Notation ev m := (@current_smooth_value R h2 (n + 1) setT hU m).
Local Notation hE m := (@current_smooth_space_laws R h2 (n + 1) setT hU m).
Local Notation N0 := (@current_form_comass R h2 (n + 1) 0).
Local Notation hN0 := (@current_form_comass_real_norm R h2 (n + 1) 0).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation dX m := (@smooth_current_exterior_derivative R h2 (n + 1) m
  setT hU).
Local Notation Y := (@normal_top_height R n).
Local Notation scm := (@scalar_coefficient_linear_map R R^o).
Local Notation elast := (@coordinate_basis R (n + 1) (rshift n ord0)).
Local Notation Pdir := (@SmoothDirectionalDerivative.operator R X
  (A_m X R^o 0) NX N0 hNX hN0 setT (E 0) (ev 0) (hE 0)
  (@current_smooth_derivatives R h2 (n + 1) setT hU 0)
  (@current_smooth_derivative_laws R h2 (n + 1) setT hU 0) elast).

(** Source for [normal_top_cutoff_coefficient]: beta_j has at every r a
    derivative beta_j'(r), Federer 4.5.8, p. 481 (beta_j in D^0(R));
    the differential is t |-> t beta_j'(r).  Supplied proof detail. *)
Lemma normal_top_cutoff_coefficient j r : exists v : R,
  has_norm_differential NA NA (fun _ => True) (normal_top_cutoff j) r
    (scm v).
Proof.
have [D hD] := (norm_class_firstP hNA hNA (fun _ => True)
  (normal_top_cutoff j)).1 (@normal_top_cutoff_class R j 1).
exists (D r 1); have hr := norm_class_one_differential hD (a := r) I.
suff -> : scm (D r 1) = D r by [].
apply: hom_ext => t /=.
by rewrite -[in RHS](mulr1 t) -[t * 1]/(t *: (1 : R^o)) linearZ.
Qed.

(** Source for [normal_top_cutoff_form]: the form b_j = beta_{j+1} o
    Y_{n+1} in E^0(R^{n+1}), Federer 4.5.8, p. 481 (S_j = S restricted
    (beta_j o Y_{n+1})); the index is shifted by one.  Definition. *)
Definition normal_top_cutoff_form (j : nat) : E 0 :=
  projT1 (cid (@normal_top_slab_form_exists R h2 n j.+1)).

(** Source for [normal_top_cutoff_form_value]: the values of b_j,
    Federer 4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_cutoff_form_value j x :
  ev 0 (normal_top_cutoff_form j) x = zf (normal_top_slab_cutoff j.+1 x).
Proof. exact: (projT2 (cid (@normal_top_slab_form_exists R h2 n j.+1))). Qed.

(** Source for [normal_top_cutoff_direction]: the directional
    derivative D_{n+1} b_j = beta_j' o Y_{n+1} in E^0(R^{n+1}), Federer
    4.5.8, p. 481 (the factor beta_j' o Y_{n+1} of "S restricted
    (beta_j' o Y_{n+1}) DY_{n+1}"; 4.1.1, p. 346).  Definition. *)
Definition normal_top_cutoff_direction (j : nat) : E 0 :=
  Pdir (normal_top_cutoff_form j).

(** Source for [normal_top_cutoff_derivative]: at x, with v =
    beta_j'(Y_{n+1}(x)), d b_j(x) = v DY_{n+1} and (D_{n+1} b_j)(x) = v,
    Federer 4.5.8, p. 481 (4.1.6, p. 352, in degree 0).  Supplied
    proof detail. *)
Lemma normal_top_cutoff_derivative j x : exists v : R,
  [/\ has_norm_differential NA NA (fun _ => True) (normal_top_cutoff j.+1)
    (Y x) (scm v),
    ev 1 (dX 0 (normal_top_cutoff_form j)) x =
      v *: @normal_top_last_covector R n &
    ev 0 (normal_top_cutoff_direction j) x = zf v].
Proof.
have [v hv] := normal_top_cutoff_coefficient j.+1 (Y x).
have hb := normal_top_slab_cutoff_differential hv.
have hz := norm_differential_linear_postcompose hNX hNA hN0 hb
  (@current_scalar_zero_form_bounded R h2 (n + 1)).
have hf : ev 0 (normal_top_cutoff_form j) =
    (fun y => zf (normal_top_slab_cutoff j.+1 y)).
  by apply: funext => y; exact: normal_top_cutoff_form_value.
have [D [hD hExt]] := @smooth_current_exterior_derivative_actual R h2
  (n + 1) 0 setT hU (normal_top_cutoff_form j) x I.
rewrite hf in hD.
have hDz := norm_differential_unique hNX hN0 hD hz.
exists v; split=> //.
- apply: (exterior_differential_value_unique hExt).
  have -> : D = hom_comp (hom_of_linear (@zero_form R X R^o))
      (hom_comp (scm v) Y) by rewrite hDz; apply: hom_ext.
  have -> : v *: @normal_top_last_covector R n =
      one_form (hom_comp (scm v) Y).
    apply: one_hom_injective; apply: hom_ext => w.
    rewrite linearZ hom_scaleE !one_homE !one_formE hom_compE.
    rewrite normal_top_height_value /normal_top_last_covector.
    by rewrite /euclidean_coordinate_form /=; exact: mulrC.
  exact: exterior_differential_zero_value.
- rewrite /normal_top_cutoff_direction.
  have hD0 : has_norm_differential NX N0 setT
      (ev 0 (normal_top_cutoff_form j)) x D by rewrite hf.
  rewrite (smooth_directional_ordinary_evaluation
    (@current_smooth_derivative_laws R h2 (n + 1) setT hU 0)
    (SmoothDirectionalDerivative.laws _ _ _) (x := x) I hD0) hDz.
  have hY1 : Y elast = 1 by rewrite normal_top_height_value ffunE eqxx.
  by rewrite hom_compE hom_compE hY1 /= scale1r.
Qed.

End NormalTopCutoffDerivative.
