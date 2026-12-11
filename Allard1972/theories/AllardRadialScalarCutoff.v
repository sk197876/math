(** Allard (1972), proof of 5.1(1), pp. 444–445.
    A scalar bump with a plateau and bounded derivative
    provides the cutoff for the approximation near
    the centre of the radial field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology normedtype lra.
From Federer Require Import Hom RealNormUP ScalarCoefficients NormDifferentialUP NormRegularity
  NormRegularityOperations NormDifferentialArithmetic NormClassOneUP NormClassOneDirectionalField
  NormDifferentialLocalMaximum NormHigherCurveDerivativeUP NormUnitBumpUP NormUnitBumpSealed
  ContinuousMultilinearSealed ContinuousMultilinearUP NormMetric NormCompactFunctionBound
  NormMetricScaleContinuity RealMetricBackground.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardRadialScalarCutoff.
Variable R : realType.
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hAbs := (@scalar_absolute_value_norm R).

Local Lemma allard_radial_squared_bilinear :
  norm_squared_bilinear_form abs (fun s t : R^o => s * t).
Proof.
split.
- split; first exact: scalar_bilinear.
  exists 1; split; first exact: ler01.
  by move=> s t; rewrite normrM mul1r.
- by move=> t; rewrite -normrX (ger0_norm (sqr_ge0 t)) expr2.
Qed.

Definition allard_radial_scalar_cutoff :=
  @NormUnitBump.value R R^o abs (fun s t : R^o => s*t) hAbs allard_radial_squared_bilinear.

Theorem allard_radial_scalar_cutoff_laws :
  exists d : R^o -> R^o, exists M : R,
    [ /\ 0 < M,
      (forall t, 0 <= allard_radial_scalar_cutoff t <= 1),
      (forall t, `|t| <= 1 -> allard_radial_scalar_cutoff t = 1),
      (forall t, 2 <= `|t| -> allard_radial_scalar_cutoff t = 0 /\ d t = 0) &
      norm_class_all_orders hAbs hAbs setT allard_radial_scalar_cutoff /\
      (forall t, `|d t| <= M) /\
      (forall t, has_norm_differential abs abs setT allard_radial_scalar_cutoff t
        (scalar_coefficient_linear_map (d t))) ].
Proof.
pose chi := allard_radial_scalar_cutoff.
have laws := @NormUnitBump.laws R R^o abs (fun s t : R^o => s*t) hAbs allard_radial_squared_bilinear.
have smooth : norm_class_all_orders hAbs hAbs setT chi.
  move=> k; exact: (@NormUnitBump.smooth R R^o abs (fun s t : R^o => s*t) hAbs
    allard_radial_squared_bilinear _ _ _
    (fun i => @ContinuousMultilinear.laws R i R^o R^o abs abs hAbs hAbs) k).
have range t : 0 <= chi t <= 1 := norm_unit_bump_range laws t.
have plateau t : `|t| <= 1 -> chi t = 1.
  exact: (@norm_unit_bump_inner R R^o abs chi laws t).
have off t : 2 <= `|t| -> chi t = 0.
  exact: (@norm_unit_bump_outer R R^o abs chi laws t).
have [D class_one] := (@norm_class_firstP R R^o R^o abs abs hAbs hAbs setT chi).1 (smooth 1%N).
have derivative t := @norm_class_one_differential R R^o R^o abs abs
  setT chi D class_one t Logic.I.
pose d t := D t 1.
have derivative_off t : 2 <= `|t| -> d t = 0.
  move=> outside.
  have minus_derivative := @norm_differential_scale R R^o R^o abs abs hAbs hAbs
    setT chi t (D t) (-1) (derivative t).
  have minus_maximum : exists r : R, 0 < r /\ forall h : R^o, `|h| < r ->
      (-1 : R) *: (chi (t+h) : R^o) <= (-1 : R) *: (chi t : R^o).
    exists 1; split; first exact: ltr01.
    move=> h _; rewrite (off t outside) scaler0 !scaleN1r oppr_le0.
    exact: (andP (range _)).1.
  have h := @norm_differential_local_maximum_zero R R^o abs hAbs setT
    (fun x => (-1 : R) *: (chi x : R^o)) t ((-1 : R) *: D t)
    minus_derivative minus_maximum 1.
  rewrite hom_scaleE scaleN1r in h.
  by rewrite /d -(opprK (D t 1)) h oppr0.
pose K : set (real_norm_metric_space hAbs) := [set t | `|t| <= 2].
have compact_K : compact K.
  pose emb := fun t : real_line_metric R => (t : real_norm_metric_space hAbs).
  have cont_emb : continuous emb.
    apply: (@metric_fixed_lipschitz_continuous R _ _ _ 1 ler01)=> u v.
    by change (`|u-v| <= 1 * `|u-v|); rewrite mul1r.
  have eq_K : K = emb @` [set t : real_line_metric R | (-2 <= t) && (t <= 2)].
    apply/seteqP; split=> x.
    - move=> hx; exists x; last by [].
      by change (is_true ((-2 <= x) && (x <= 2))); rewrite -ler_norml.
    - move=> [y hy <-]; change (is_true (`|y| <= 2)).
      by rewrite ler_norml.
  rewrite eq_K.
  exact: continuous_compact (continuous_subspaceT cont_emb) (@segment_compact R (-2) 2).
have continuous_d := @norm_class_one_directional_continuous R R^o R^o abs abs
  hAbs hAbs setT chi D 1 class_one.
have [M [positive_M bound_d]] := @norm_class_zero_compact_bounded R R^o R^o abs abs
  hAbs hAbs setT K d compact_K (fun _ _ => Logic.I) continuous_d.
exists d, M; split=> //.
- by move=> t ht; split; [exact: off t ht | exact: derivative_off t ht].
- split; first exact: smooth.
  split.
  + move=> t; case: (lerP `|t| 2)=> [inside|outside]; first exact: bound_d t inside.
    by rewrite (derivative_off t (ltW outside)) normr0 ltW.
  + move=> t; suffices <- : D t = scalar_coefficient_linear_map (d t) by exact: derivative.
    apply: hom_ext=> x.
    change (D t x = (x : R) *: D t 1).
    have h : hom_as_linear (D t) ((x : R) *: (1 : R^o)) =
        (x : R) *: hom_as_linear (D t) 1 by rewrite linearZ.
    change (D t ((x : R) * 1) = (x : R) *: D t 1) in h.
    by rewrite mulr1 in h.
Qed.

End AllardRadialScalarCutoff.
