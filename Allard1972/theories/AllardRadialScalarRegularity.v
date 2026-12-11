(** Allard (1972), proof of 5.1(1), pp. 444–445.
    The actual derivative of a compactly supported
    smooth scalar profile is continuous, vanishes
    off the support, and bounds the Lipschitz constant
    of the profile. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology normedtype.
From Federer Require Import RealMetricBackground RealNormUP NormMetric Hom
  NormRegularity NormClassOneUP NormClassOneDirectionalField NormClassZeroTopology
  NormDifferentialUP NormDifferentialDirectional NormHigherCurveDerivativeUP
  NormCompactFunctionBound NormDifferentialConvexBound InnerConvex SmoothCompactSet
  NormPowerScalar ScalarNormExtendedEmbedding CompactSupportFunctionUP NormMetricScaleContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialScalarRegularity.
Variable R : realType.
Local Notation S := (real_line_metric R).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation N := (fun x : R^o => `|x|).
Local Notation SN := (real_norm_metric_space hAbs).
Local Notation Kc := (@compactly_supported_continuous_functions R S).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Variables theta derivative : R^o -> R^o.

Lemma allard_radial_scalar_class_zero_continuous (f : R^o -> R^o) :
  norm_class_zero N N setT f -> continuous (f : S -> S).
Proof.
move=> class_f x.
have cf := @norm_class_zero_continuous_at R R^o R^o N N hAbs hAbs setT f x class_f Logic.I.
have incoming := continuous_comp (@real_scalar_norm_identity_continuous R x) cf.
exact: (continuous_comp incoming (@scalar_norm_real_identity_continuous R (f x))).
Qed.

Local Lemma scalar_derivative_class_zero :
  norm_class_all_orders hAbs hAbs setT theta ->
  (forall x, has_norm_differential N N setT theta x (coef (derivative x))) ->
  norm_class_zero N N setT derivative.
Proof.
move=> smooth derivative_theta.
have [D class_one] := (@norm_class_firstP R R^o R^o N N hAbs hAbs setT theta).1 (smooth 1%N).
have D_eq x : D x = coef (derivative x).
  exact: (norm_differential_unique hAbs hAbs
    (@norm_class_one_differential R R^o R^o N N setT theta D class_one x Logic.I)
    (derivative_theta x)).
have -> : derivative = (fun x => D x 1).
  apply: funext=> x; rewrite D_eq.
  by change (derivative x = 1 * derivative x); rewrite mul1r.
exact: (@norm_class_one_directional_continuous R R^o R^o N N hAbs hAbs setT theta D 1 class_one).
Qed.

Theorem allard_radial_scalar_derivative_regular :
  norm_class_all_orders hAbs hAbs setT theta ->
  (forall x, has_norm_differential N N setT theta x (coef (derivative x))) ->
  continuous (derivative : S -> S).
Proof.
move=> smooth derivative_theta.
exact: allard_radial_scalar_class_zero_continuous (scalar_derivative_class_zero smooth derivative_theta).
Qed.

Theorem allard_radial_compact_scalar_bounds :
  norm_class_all_orders hAbs hAbs setT theta -> Kc theta ->
  (forall x, has_norm_differential N N setT theta x (coef (derivative x))) ->
  Kc derivative /\ exists M : R,
    [ /\ 0 < M,
      (forall x, `|derivative x| <= M) &
      forall x y, `|theta x-theta y| <= M * `|x-y| ].
Proof.
move=> smooth compact_theta derivative_theta.
have cont_d := allard_radial_scalar_derivative_regular smooth derivative_theta.
pose K := real_function_support theta.
have compact_K : compact (K : set S) := compact_theta.2.
pose emb := fun t : S => (t : SN).
have compact_KN : compact (K : set SN).
  have -> : (K : set SN) = emb @` K.
    apply/seteqP; split=> x; first by move=> hx; exists x.
    by move=> [y hy <-].
  exact: continuous_compact (continuous_subspaceT (@real_scalar_norm_identity_continuous R)) compact_K.
pose K0 := @Build_smooth_compact_set R R^o N hAbs setT K (fun _ _ => Logic.I) compact_KN.
have zero_d x : ~ K x -> derivative x = 0.
  move=> hx.
  have h := @norm_differential_zero_off_compact R R^o R^o N N hAbs hAbs K0 theta
    (fun t => coef (derivative t)) (fun t => @real_function_zero_off_support R S theta t)
    derivative_theta x hx.
  have hv := congr1 (fun F : Hom R^o R^o => F 1) h.
  by change (1 * derivative x = 0) in hv; rewrite mul1r in hv.
split.
- split; first exact: cont_d.
  exact: (@real_function_compact_support_in_closed_set R S derivative K compact_K
    (@real_function_support_closed R S theta) zero_d).
have [M [positive_M bounded]] := @norm_class_zero_compact_bounded R R^o R^o N N hAbs hAbs
  setT K derivative compact_KN (fun _ _ => Logic.I) (scalar_derivative_class_zero smooth derivative_theta).
have bound_d x : `|derivative x| <= M.
  case: (pselect (K x))=> hx; first exact: bounded x hx.
  by rewrite (zero_d x hx) normr0 ltW.
exists M; split; [exact positive_M | exact bound_d |].
have convex : @is_inner_convex R R^o setT by move=> x y _ _ t _ _.
have differential_bound x : setT x -> exists D : Hom R^o R^o,
    has_norm_differential N N setT theta x D /\ forall v, `|D v| <= M * `|v|.
  move=> _; exists (coef (derivative x)); split; first exact: derivative_theta.
  move=> v; change (`|v * derivative x| <= M * `|v|).
  rewrite normrM [in leRHS]mulrC.
  by apply: ler_wpM2l; [exact: normr_ge0 | exact: bound_d].
move=> x y; exact: (@norm_differential_convex_bound R R^o R^o N N hAbs hAbs setT setT
  theta M convex (ltW positive_M) differential_bound x y Logic.I Logic.I).
Qed.

End RadialScalarRegularity.
