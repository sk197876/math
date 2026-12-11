(** Federer (1969), 5.2.3, p. 534: scalar trigonometric
    background for the converse of the Legendre necessity
    proved in EllipticLegendreNecessity.v. The sealed circular
    sine and cosine are of class one, and the cosine satisfies
    the difference and product formulas used to expand the
    approximating kernels into real Fourier modes. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets topology normedtype ring lra.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  NormDifferentialScalar NormDifferentialLocal NormedCurveDerivativeUP
  NormHigherCurveDerivativeUP NormClassOneUP NormClassOneLaws NormRegularity
  RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed
  CircularScalarLipschitz.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.

Section Trigonometry.
Variable R : realType.
Local Notation S := (@CircularTrigonometry.sine R).
Local Notation C := (@CircularTrigonometry.cosine R).
Local Notation ht := (@CircularTrigonometry.laws R).
Local Notation hb := (circular_trig_basic ht).
Local Notation hN := (@scalar_absolute_value_norm R).
Local Notation N := (fun t : R^o => `|t|).

(** Source for [circular_cosine_full_differential]: the
    actual differential of the cosine, the scalar factor of
    the real Fourier modes behind Federer 5.2.3, p. 534. *)
Lemma circular_cosine_full_differential a :
  has_norm_differential N N (fun _ => True) C a
    (@scalar_coefficient_linear_map R R^o (- S a)).
Proof.
apply: (@norm_differential_real_source R R^o N hN (fun _ => True) C a _).2.
split.
- exists 1; split; first exact: ltr01; by move=> h _.
- change (has_normed_curve_derivative N C a (1 * (- S a))).
  rewrite mul1r scalar_normed_curve_derivative.
  exact: real_cosine_derivative hb a.
Qed.

(** Source for [circular_sine_class_one]: the sine is of
    class one, Federer 3.1.1, p. 210, for the real Fourier
    modes behind 5.2.3, p. 534. *)
Lemma circular_sine_class_one : norm_class hN hN (fun _ => True) S 1%N.
Proof.
apply: (@norm_class_firstP R R^o R^o N N hN hN (fun _ => True) S).2.
pose D a := @scalar_coefficient_linear_map R R^o (C a).
have hD a : has_norm_differential N N (fun _ => True) S a (D a) :=
  @circular_sine_full_differential R a.
exists D; constructor.
- exact: (@norm_everywhere_differentiable_class_zero R R^o R^o N N hN
    (fun _ => True) S D (fun a _ => hD a)).
- by move=> a _; exact: hD.
- move=> a _ eps he.
  have [d [hd hCnear]] :=
    norm_differential_continuous_at hN (circular_cosine_full_differential a) he.
  exists d; split; first exact hd.
  move=> h _ hh v.
  have hBound : `|C (a + h) - C a| < eps := hCnear h Logic.I hh.
  change (is_true (`|v * C (a + h) - v * C a| <= eps * `|v|)).
  rewrite -mulrBr normrM [eps * _]mulrC.
  exact (ler_wpM2l (normr_ge0 v) (ltW hBound)).
Qed.

(** Source for [circular_cosine_class_one]: the cosine is of
    class one, Federer 3.1.1, p. 210, for the real Fourier
    modes behind 5.2.3, p. 534. *)
Lemma circular_cosine_class_one : norm_class hN hN (fun _ => True) C 1%N.
Proof.
apply: (@norm_class_firstP R R^o R^o N N hN hN (fun _ => True) C).2.
pose D a := @scalar_coefficient_linear_map R R^o (- S a).
have hD a : has_norm_differential N N (fun _ => True) C a (D a) :=
  circular_cosine_full_differential a.
exists D; constructor.
- exact: (@norm_everywhere_differentiable_class_zero R R^o R^o N N hN
    (fun _ => True) C D (fun a _ => hD a)).
- by move=> a _; exact: hD.
- move=> a _ eps he.
  have [d [hd hSnear]] :=
    norm_differential_continuous_at hN
      (@circular_sine_full_differential R a) he.
  exists d; split; first exact hd.
  move=> h _ hh v.
  have hBound : `|S (a + h) - S a| < eps := hSnear h Logic.I hh.
  change (is_true (`|v * - S (a + h) - v * - S a| <= eps * `|v|)).
  rewrite -mulrBr normrM [eps * _]mulrC opprK addrC -opprB normrN.
  exact (ler_wpM2l (normr_ge0 v) (ltW hBound)).
Qed.

(** Source for [circular_cosine_difference]: the cosine of a
    difference, used to separate the variables of the
    kernel in the Fourier argument behind 5.2.3, p. 534. *)
Lemma circular_cosine_difference x y : C (x - y) = C x * C y + S x * S y.
Proof.
rewrite (circular_trig_cosine_add ht) (circular_trig_cosine_even ht).
by rewrite (real_sine_odd hb) mulrN opprK.
Qed.

(** Source for [circular_cosine_product]: the product of two
    cosines is the mean of the cosines of the sum and the
    difference, used to expand the kernels behind 5.2.3,
    p. 534. *)
Lemma circular_cosine_product x y :
  C x * C y = (C (x + y) + C (x - y)) / 2.
Proof.
rewrite (circular_trig_cosine_add ht) circular_cosine_difference.
by field.
Qed.
End Trigonometry.
