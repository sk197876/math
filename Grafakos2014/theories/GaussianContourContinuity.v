(** Grafakos (2014), Example 2.2.9, pp. 108–109.
    The contour integrands and their displayed derivatives are
    joint continuous real functions of the two coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology num_normedtype normed_module realfun.
From Federer Require Import RealNormUP NormDifferentialUP NormDifferentialLocal
  NormClassOneUP NormClassZeroTopology NormMetric LocalUniquenessExample RealMetricBackground
  TopologicalProductMaps RealExponentialSealed RealExponentialDifferential
  CircularTrigonometrySealed CircularScalarLipschitz EllipticLegendreTrigonometry.
From Grafakos2014 Require Import GaussianContourDifferential.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContourContinuity.
Variable R : realType.
Local Notation M := (real_line_metric R).
Local Notation P := [the topologicalType of (M*M)%type].
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation exp := (@RealExponential.exponential R).
Local Notation cos := (@CircularTrigonometry.cosine R).
Local Notation sin := (@CircularTrigonometry.sine R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).

Lemma grafakos_scalar_differential_continuous (f : R^o -> R^o) :
  (forall x, exists L, has_norm_differential NS NS setT f x L) ->
  continuous (f : M -> M).
Proof.
move=> hd.
have hc : norm_class_zero NS NS setT f.
  move=> x _; have [L hL] := hd x; split.
  - exact: norm_differential_interior hL.
  move=> e he; exact: (@norm_differential_continuous_at R R^o R^o NS NS GS setT f x L hL e he).
move=> x.
have hx := @norm_class_zero_continuous_at R R^o R^o NS NS GS GS setT f x hc Logic.I.
exact: (continuous_comp (@scalar_line_to_norm_continuous R x)
  (continuous_comp hx (@scalar_norm_to_line_continuous R (f x)))).
Qed.

Local Lemma pair_mul_continuous (u v : P -> M) :
  continuous u -> continuous v -> continuous (fun p : P => (u p*v p : M)).
Proof. by move=> hu hv p; exact: (@continuousM R P u v p (hu p) (hv p)). Qed.

Local Lemma pair_sub_continuous (u v : P -> M) :
  continuous u -> continuous v -> continuous (fun p : P => (u p-v p : M)).
Proof. by move=> hu hv p; exact: (@continuousB R R^o P u v p (hu p) (hv p)). Qed.

Local Lemma pair_const_continuous c : continuous (fun _ : P => (c : M)).
Proof. by move=> p; exact: cst_continuous. Qed.

Theorem grafakos_gaussian_contour_continuous :
  continuous (fun p : M*M => (grafakos_gaussian_contour_real p.1 p.2 : M)) /\
  continuous (fun p : M*M => (grafakos_gaussian_contour_imaginary p.1 p.2 : M)) /\
  continuous (fun p : M*M => (grafakos_gaussian_contour_real_dt p.1 p.2 : M)) /\
  continuous (fun p : M*M => (grafakos_gaussian_contour_imaginary_dt p.1 p.2 : M)).
Proof.
have hx := @first_projection_continuous M M.
have hy := @second_projection_continuous M M.
have hX2 : continuous (fun p : M*M => (p.1^+2 : M)).
  by move=> p; exact: (continuous_comp (@hx p) (@exprn_continuous R 2 p.1)).
have hY2 : continuous (fun p : M*M => (p.2^+2 : M)).
  by move=> p; exact: (continuous_comp (@hy p) (@exprn_continuous R 2 p.2)).
have hExp := @grafakos_scalar_differential_continuous exp (fun x => ex_intro _ _ (@real_exponential_differential R x)).
have hCos := @grafakos_scalar_differential_continuous cos (fun x => ex_intro _ _ (@circular_cosine_full_differential R x)).
have hSin := @grafakos_scalar_differential_continuous sin (fun x => ex_intro _ _ (@circular_sine_full_differential R x)).
have hA := @pair_mul_continuous _ _ (@pair_const_continuous pi) (@pair_sub_continuous _ _ hY2 hX2).
have hPhase := @pair_mul_continuous _ _ (@pair_mul_continuous _ _ (@pair_const_continuous (2*pi)) hx) hy.
have hEC : continuous (fun p : M*M => (exp (pi*(p.2^+2-p.1^+2)) : M)).
  by move=> p; exact: (continuous_comp (@hA p) (@hExp _)).
have hc : continuous (fun p : M*M => (cos (2*pi * p.1 * p.2) : M)).
  by move=> p; exact: (continuous_comp (@hPhase p) (@hCos _)).
have hs : continuous (fun p : M*M => (sin (2*pi * p.1 * p.2) : M)).
  by move=> p; exact: (continuous_comp (@hPhase p) (@hSin _)).
have hNeg : continuous (fun p : M*M => (-exp (pi*(p.2^+2-p.1^+2)) : M)).
  move=> p; exact: (@continuousN R R^o P _ p (@hEC p)).
have hXPos := @pair_mul_continuous _ _ (@pair_const_continuous (2*pi)) hx.
have hXNeg := @pair_mul_continuous _ _ (@pair_const_continuous (-2*pi)) hx.
have hYPos := @pair_mul_continuous _ _ (@pair_const_continuous (2*pi)) hy.
split; first exact: (@pair_mul_continuous _ _ hEC hc).
split; first exact: (@pair_mul_continuous _ _ hNeg hs).
split; apply: (@pair_mul_continuous _ _ hEC); apply: pair_sub_continuous.
- exact: (@pair_mul_continuous _ _ hXNeg hc).
- exact: (@pair_mul_continuous _ _ hYPos hs).
- exact: (@pair_mul_continuous _ _ hXPos hs).
exact: (@pair_mul_continuous _ _ hYPos hc).
Qed.
End ContourContinuity.
