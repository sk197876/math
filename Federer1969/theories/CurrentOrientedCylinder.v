(** Federer (1969), 4.3.15, p. 455: oriented cylinders
    and the equivalent vanishing directional derivative. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormOpenDomainLaws
  NormDifferentialConvexBound NormDifferentialScalar InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct EuclideanAdditiveGroup
  FiniteCoordinates EuclideanCoordinateMetric EuclideanCoordinateForms
  AlternatingForms CurrentCoefficientNorms CurrentSpaces CurrentEvaluation
  CurrentPointEvaluation CurrentTranslations CurrentDirectionalDerivative
  DistributionTranslationDirectional TestTranslationDirectionalCommutation SmoothTestEvaluation
  NormedCurveDerivativeUP RealCurveDerivativeUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentOrientedCylinder.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (A_m X R^o m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation NY := (@current_form_comass R h2 n m).
Local Notation hNY := (@current_form_comass_real_norm R h2 n m).
Local Notation Full := (@setT X).
Local Notation hFull := (fun x (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation DT := (@current_test_space R h2 n Full hFull m).
Local Notation E := (@current_smooth_space R h2 n Full hFull m).
Local Notation ev := (@current_smooth_value R h2 n Full hFull m).
Local Notation hE := (@current_smooth_space_laws R h2 n Full hFull m).
Local Notation D := (@current_smooth_derivatives R h2 n Full hFull m).
Local Notation hD := (@current_smooth_derivative_laws R h2 n Full hFull m).
Local Notation val := (@current_value R h2 n Full hFull m).
Local Notation tval := (@current_test_value R h2 n Full hFull m).
Local Notation translate z := (@current_translation_pushforward R h2 n m z).
Local Notation tr z := (@current_translation_test R h2 n m z).
Local Notation Dt u := (@current_directional_derivative R h2 n m Full hFull u).
Local Notation dtest u := (@current_test_directional_derivative R h2 n m Full hFull u).

(** Source for [is_oriented_current_cylinder]: the
    definition in Federer 4.3.15, p. 455. The direction
    has unit Euclidean norm. *)
Definition is_oriented_current_cylinder (u : X) (T : C) : Prop :=
  NX u = 1 /\ forall t : R, translate (t*:u) T = T.

(** Source for [current_cylinder_translation_derivative]: the
    derivative of the translated action in Federer 4.3.15,
    p. 455, using the difference quotient of 4.1.1, p. 346,
    and translated tests of 4.1.18, p. 374. *)
Local Lemma current_cylinder_translation_derivative (T : C) (psi : DT) (u : X) t :
  has_real_curve_derivative (fun s => val T (tr (s*:u) psi)) t
    (val T (tr (t*:u) (dtest u psi))).
Proof.
have h := @distribution_translation_orbit_directional R X Y NX NY hNX hNY n
  (@coordinate_basis R n) (@coordinate_basisP R n) E ev hE D hD T psi (t*:u) u.
move=> eps he.
have [r [hr hR]] := h eps he; exists r; split=> // s hs.
rewrite scalerDl mulrC.
exact: hR.
Qed.

(** Source for [current_cylinder_directional_derivative]: the
    final observation of Federer 4.3.15, p. 455. The
    same computation applies to every unit direction.
    A derivative bound of zero gives constant scalar
    test pairings by 2.2.7, p. 64, as used in 3.1.1, p. 211. *)
Theorem current_cylinder_directional_derivative (u : X) (T : C) :
  NX u = 1 -> (is_oriented_current_cylinder u T <-> Dt u T = 0).
Proof.
move=> hu.
have hTr0 psi : tr 0 psi = psi.
  apply: (smooth_test_values_extensional hE)=> x hx.
  change (tval (tr 0 psi) x = tval psi x).
  by rewrite current_translation_test_values /euclidean_translation add0r.
split.
- move=> [_ hInv]; apply: (@current_values_extensional R h2 n m Full hFull)=> psi.
  have hDer := current_cylinder_translation_derivative T psi u 0.
  have hPair t : val T (tr (t*:u) psi) = val T psi.
    by rewrite -current_translation_pushforward_action hInv.
  have hFun : (fun t => val T (tr (t*:u) psi)) = (fun _ : R => val T psi).
    exact: funext hPair.
  rewrite hFun scale0r hTr0 in hDer.
  have hZero : has_real_curve_derivative (fun _ : R => val T psi) 0 0.
    rewrite /has_real_curve_derivative.
    have -> : (fun s : R => (val T psi-val T psi)/s) = (fun _ : R => 0) by apply: funext=> s; rewrite subrr mul0r.
    exact: punctured_real_constant_limit.
  have hVal := punctured_real_limit_unique hDer hZero.
  by rewrite current_directional_derivative_evaluation hVal oppr0 linear0 hom_zeroE.
- move=> hZero; split=> // t.
  apply: (@current_values_extensional R h2 n m Full hFull)=> psi.
  pose a s := val T (tr (s*:u) psi).
  have hDer s : has_real_curve_derivative a s 0.
    have h := current_cylinder_translation_derivative T psi u s.
    have hComm : dtest u (tr (s*:u) psi) = tr (s*:u) (dtest u psi).
      exact: (@test_translation_directional_commutation R X Y NX NY hNX hNY
        E ev hE D hD u (s*:u) psi).
    have hV := congr1 (fun P => val P (tr (s*:u) psi)) hZero.
    rewrite current_directional_derivative_evaluation hComm linear0 hom_zeroE in hV.
    have hV0 := congr1 (fun t : R => -t) hV.
    by rewrite opprK oppr0 in hV0; rewrite hV0 in h.
  have hDiff s : has_norm_differential (fun x : R^o => `|x|) (fun x : R^o => `|x|)
      (@setT R^o) a s (0 : Hom R^o R^o).
    apply: (@norm_differential_real_source R R^o _ (@scalar_absolute_value_norm R) _ a s 0).2.
    split.
    + exists 1; split; first exact: ltr01.
      by move=> x _.
    rewrite hom_zeroE.
    move=> eps he; have [d [hd hSmall]] := hDer s eps he.
    exists d; split=> // r hr.
    change (is_true (`|(r^-1 * (a (s+r)-a s))-0| < eps)).
    by rewrite mulrC; exact: hSmall r hr.
  have hConv x y : @setT R^o x -> @setT R^o y ->
      forall s : R, 0 <= s -> s <= 1 -> @setT R^o ((1-s)*:x+s*:y).
    by [].
  have hBound s : @setT R^o s -> exists L : Hom R^o R^o,
      has_norm_differential (fun x : R^o => `|x|) (fun x : R^o => `|x|) (@setT R^o) a s L /\
      forall v, `|L v| <= 0*`|v|.
    move=> _; exists 0; split; first exact: hDiff.
    by move=> v; rewrite hom_zeroE normr0 mul0r.
  have hEq := @norm_differential_convex_bound R R^o R^o _ _
    (@scalar_absolute_value_norm R) (@scalar_absolute_value_norm R)
    setT setT a 0 hConv (lexx _) hBound t 0 Logic.I Logic.I.
  rewrite mul0r normr_le0 subr_eq0 in hEq.
  by rewrite current_translation_pushforward_action; move/eqP: hEq; rewrite /a scale0r hTr0.
Qed.

(** Source for [federer_4_3_15_coordinate]: the last assertion of
    Federer 4.3.15, p. 455, with the original coordinate vector
    of unit norm by 1.7.1, p. 28. *)
Theorem federer_4_3_15_coordinate (i : 'I_n) (T : C) :
  is_oriented_current_cylinder (@coordinate_basis R n i) T <->
  Dt (@coordinate_basis R n i) T = 0.
Proof.
apply: current_cylinder_directional_derivative.
exact: euclidean_coordinate_unit_norm.
Qed.

(** Source for [current_cylinder_zero]: the zero current
    satisfies the definition in Federer 4.3.15, p. 455,
    in every degree and every unit direction. *)
Lemma current_cylinder_zero (u : X) :
  NX u = 1 -> is_oriented_current_cylinder u (0 : C).
Proof.
move=> hu; split=> // t.
apply: (@current_values_extensional R h2 n m Full hFull)=> psi.
rewrite current_translation_pushforward_action.
change (@current_point_evaluation R h2 n m Full hFull (tr (t*:u) psi) 0 =
  @current_point_evaluation R h2 n m Full hFull psi 0).
by rewrite !linear0.
Qed.
End CurrentOrientedCylinder.
