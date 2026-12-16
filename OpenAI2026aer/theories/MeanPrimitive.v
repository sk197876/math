(** OpenAI (2026), Lemma 2.1(3), blueprint lt:monotonicity.
    A primitive for the nonnegative radial test function. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import Bilinear Hom RealNormUP NormDifferentialUP NormHigherCurveDerivativeUP
  NormDifferentialLinear NormDifferentialLocal NormDifferentialDirectional
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialArithmetic
  ContinuousMultilinearUP ContinuousMultilinearSealed ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth ScalarClassZeroMeasurable
  RealCurveDerivativeUP RealCurveDerivativeLaws RealCurvePolynomialDerivatives
  RealCurveDerivativeAlgebra RealMetricBackground NormMetric NormMetricScaleContinuity
  RealOpenIntervals NormDifferentialLocalMaximum ScalarCoefficients.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import InwardCalculus.

From Federer Require Import BoundedScalarPrefixPrimitive ContinuousScalarPrefixDifferentiation
  BoundedScalarPrefixIncrements ScalarSmoothPrimitive.
From OpenAI2026aer Require Import MeanCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanPrimitive.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Local Notation D := (@has_real_curve_derivative R).
Local Notation A := (@real_open_interval R 0 1).

(** Source for [aer_mean_primitive]: blueprint lt:monotonicity,
    following eq:lt:mon:identity. Integrate the smooth profile
    by the prefix integral of Federer (1969), 3.2.33, p. 270. *)
Lemma aer_mean_primitive (psi : R -> R) :
  norm_class_all_orders GA GA setT psi -> (forall t, 0 <= psi t <= 1) ->
  exists g : R -> R, [ /\ norm_class_all_orders GA GA A g,
    forall t, A t -> has_norm_differential abs abs A g t (coef (psi t)) &
    forall x y, A x -> A y -> x <= y ->
      0 <= g y-g x /\ ((forall t, x <= t <= y -> psi t = 0) -> g y-g x = 0) ].
Proof.
move=> smooth bound.
have c0 : norm_class_zero abs abs setT psi := (smooth 0%N).1.
have [g prefix] := bounded_scalar_prefix_primitive_exists
  (scalar_class_zero_extended_measurable c0) bound.
have interior t (at_ : A t) : norm_domain_interior abs A t.
  have [t0 t1] := at_.
  exists (Num.min t (1-t)); split; first by rewrite lt_min subr_gt0 t0 t1.
  move=> v; rewrite lt_min !ltr_norml=> /andP[/andP[l _] /andP[_ u]].
  by split; lra.
have actual t (at_ : A t) := continuous_scalar_prefix_derivative c0 prefix at_.
have dg t (at_ : A t) : has_norm_differential abs abs A g t (coef (psi t)).
  exact (@norm_differential_restrict R R^o R^o abs abs setT A g t _
    (fun _ _ => I) (interior t at_) (real_curve_derivative_full_differential (actual t at_))).
have cp : norm_class_all_orders GA GA A psi.
  move=> j; exact (@norm_class_open_restriction R R^o R^o abs abs GA GA setT A psi j
    (fun _ _ => I) interior (smooth j)).
exists g; split=> //; first exact: (scalar_primitive_of_smooth_density_smooth cp dg).
move=> x y ax ay xy.
have low := (andP (bounded_scalar_prefix_increment bound prefix (ltW ax.1) xy (ltW ay.2))).1.
split=> // zero.
have high : g y - g x <= 0*(y-x).
  apply: (@aer_upper_slope R g x y 0 xy)=> t xty.
  have at_ : A t by split; [exact: lt_le_trans ax.1 (andP xty).1 | exact: le_lt_trans (andP xty).2 ay.2].
  exists (psi t); split; first exact: actual.
  by rewrite (zero t xty).
by apply/eqP; rewrite eq_le low; rewrite mul0r in high; rewrite high.
Qed.
Variables (a b : R) (f df : R -> R).
Hypothesis profile : aer_mean_cutoff a b f df.

(** Source for [aer_mean_scalar_test]: blueprint lt:monotonicity,
    following eq:lt:mon:identity. Use the variable
    t = (1 + squared distance divided by the squared outer radius) / 4.
    The ball corresponds to 1/4 <= t < 1/2. *)
Theorem aer_mean_scalar_test (s : R) :
  0 <= s -> exists g : R -> R,
    [ /\ norm_class_all_orders GA GA A g,
      forall t, A t -> has_norm_differential abs abs A g t (coef (f (s*(4*t-1)))) &
      forall t, 0 < t <= 1/2 -> 0 <= g (1/2)-g t /\
        (b <= s*(4*t-1) -> g (1/2)-g t = 0) ].
Proof.
move=> s0.
pose psi (t : R^o) : R^o := f (s*(4*t-1)).
have smooth : norm_class_all_orders GA GA setT psi.
  have law := allard_slice_smooth_comp (allard_slice_smooth_affine (s*4) (-s))
    (aer_mean_profile profile).
  move=> j; apply: (norm_class_domain_agreement _ (law.1 j))=> t _.
  rewrite /psi; congr (f _); ring.
have [g [cg dg inc]] := aer_mean_primitive smooth (fun t => aer_mean_range profile _).
exists g; split=> // t /andP[t0 t1].
have half : A (1/2) by split; lra.
have at_ : A t by split=> //; lra.
have [low zero] := inc _ _ at_ half t1.
split=> // high; apply: zero=> u /andP[tu _].
apply: (aer_mean_outer profile _).1.
exact: (le_trans high (ler_wpM2l s0 (lerD (ler_wpM2l (ler0n _ 4) tu) (lexx _)))).
Qed.
End MeanPrimitive.
