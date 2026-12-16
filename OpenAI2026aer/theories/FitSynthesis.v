(** OpenAI (2026), Lemma 7.1. Uniform convergence on every set of parameters *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal topology set_interval normedtype ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From Federer Require Import RealTrigonometryUP CircularTrigonometryUP
  CircularTrigonometrySealed ComplexScalarCoordinateBounds.
From Federer Require Import RealMetricBackground RealCurveDerivativeUP
  RealDerivativeContinuity RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From OpenAI2026aer Require Import ContactAction ContactInterval ContactPrimitive
  FitPhase FitCurve FitContinuous FitSumUP FitSumExistence FitSum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports.

Section FitSynthesis.
Variable R : realType.
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation re := (@ComplexScalars.re R).
Local Notation im := (@ComplexScalars.im R).
Local Notation law := (ComplexScalars.laws R).
Local Notation S := (@CircularTrigonometry.sine R).
Local Notation K := (@CircularTrigonometry.cosine R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation trig := (@CircularTrigonometry.laws R).
Local Notation basic := (circular_trig_basic trig).
Local Notation line := (real_line_metric R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation c := (@aer_fit_complex R).
Local Notation P := (@aer_fit_phase R).
Local Notation ct := (@aer_fit_continuous R).
Local Notation dc := (@aer_fit_derivative R).
Local Notation sc f := (continuous (f : line -> line)).
Local Notation CR := (restricted_space emb C^o).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation complete := (@complex_scalar_norm_complete R).

(** Source for [aer_fit_continuous_limit]: blueprint eq:ce:inverse.
    A scalar function which admits continuous approximations to
    arbitrary uniform accuracy is continuous. *)
Lemma aer_fit_continuous_limit (f : R -> R) :
  (forall e : R, 0 < e -> exists g : R -> R,
    sc g /\ forall x, `|f x-g x| < e) -> sc f.
Proof.
move=> approx x D0 open0.
have [r rp low] := proj1 (metricType_numDomainType.nbhs_mdistP (f x : line) _) open0.
have pos : 0 < r := rp.
have small : 0 < r/3 by rewrite divr_gt0.
have [g [cg bound]] := approx _ small.
have cent : nbhs (g x : line) [set y : line | mdist (g x : line) y < r/3].
  apply: (proj2 (metricType_numDomainType.nbhs_mdistP (g x : line) _)).
  by exists (r/3).
have close : nbhs (x : line) [set y : line | mdist (g x : line) (g y) < r/3]
  := cg x _ cent.
change (nbhs (x : line) (f @^-1` D0)).
apply: (filterS _ close)=> y hit; apply: low.
have near : mdist (g x : line) (g y) < r/3 := hit.
rewrite real_line_metric_distanceE in near.
change (is_true (mdist (f x : line) (f y) < r)).
rewrite real_line_metric_distanceE.
have hx := bound x.
have hy := bound y.
have tri := ler_normD (f x-g x) (g x-g y).
have end0 := ler_normD (f x-g y) (g y-f y).
rewrite addrA subrK in tri.
rewrite addrA subrK in end0.
rewrite [ `|g y-f y|]distrC in end0.
by lra.
Qed.

(** Source for [aer_fit_complex_limit]: blueprint eq:ce:inverse.
    Apply the scalar result to the two coordinates. *)
Lemma aer_fit_complex_limit (f : R -> C) :
  (forall e : R, 0 < e -> exists g : R -> C,
    ct g /\ forall x, N (f x-g x) < e) -> ct f.
Proof.
move=> approx; split; apply: aer_fit_continuous_limit=> e ep;
  have [g [[gr gi] bound]] := approx _ ep.
- exists (fun x => re (g x)); split=> // x.
  have le := complex_modulus_real_part_bound (f x-g x).
  rewrite (complex_re_add law) re_neg in le; exact (le_lt_trans le (bound x)).
exists (fun x => im (g x)); split=> // x.
have le := complex_modulus_imaginary_part_bound (f x-g x).
rewrite (complex_im_add law) im_neg in le; exact (le_lt_trans le (bound x)).
Qed.

Variables (I : choiceType) (X : Type) (a : I -> C) (h : I -> X -> C).
Variable M : R.
Local Notation abs := (@aer_fit_absolute R I CR N).
Local Notation series := (@aer_fit_series R I CR N gn).
Local Notation terms x := (fun i => a i*h i x).

(** Source for [aer_fit_synthesis]: blueprint eq:ce:inverse.
    Sum the modes against their coefficients. *)
Definition aer_fit_synthesis x := series (terms x).

Hypotheses (modulus : forall i x, N (h i x) = 1) (bd : abs a M).

(** Source for [aer_fit_synthesis_absolute]: blueprint eq:ce:inverse.
    The absolute bound on the coefficients also bounds every
    family of terms. *)
Lemma aer_fit_synthesis_absolute x : abs (terms x) M.
Proof.
move=> A; under eq_bigr do rewrite complex_modulus_mul modulus mulr1.
exact (bd A).
Qed.

(** Source for [aer_fit_synthesis_bound]: blueprint eq:ce:inverse.
    The bound on the value is independent of the parameter. *)
Lemma aer_fit_synthesis_bound x : N (aer_fit_synthesis x) <= M.
Proof.
exact (@aer_fit_series_bound R I CR N gn complete _ _ (aer_fit_synthesis_absolute x)).
Qed.

(** Source for [aer_fit_synthesis_limit]: blueprint eq:ce:inverse.
    All sufficiently large finite sums approximate the limit
    uniformly in the parameter. *)
Theorem aer_fit_synthesis_limit e :
  0 < e -> exists A : {fset I}, forall B : {fset I}, A `<=` B ->
    forall x, N (aer_fit_synthesis x-\sum_(i <- B) a i*h i x) < e.
Proof.
move=> ep.
have half : 0 < e/2 by lra.
have [A tail] := aer_fit_absolute_core bd half.
exists A=> B sub x.
have conv := @aer_fit_series_converges R I CR N gn complete _ _
  (aer_fit_synthesis_absolute x).
have [D0 hit] := conv _ half.
pose D1 := B `|` D0.
have subB : B `<=` D1 := fsubsetUl _ _.
have subA : A `<=` D1 := fsubset_trans sub subB.
have subD : D0 `<=` D1 := fsubsetUr _ _.
have over := hit D1 subD.
have small := tail D1 subA.
pose s := fun D : {fset I} => \sum_(i <- D) N (a i).
have top : s B <= s D1.
  rewrite /s (aer_fit_sum_partition _ subB) lerDl.
  by apply: sumr_ge0=> i _; exact: complex_modulus_ge0.
have base : s A <= s B.
  rewrite /s (aer_fit_sum_partition _ sub) lerDl.
  by apply: sumr_ge0=> i _; exact: complex_modulus_ge0.
have eqn : s D1 = s A+s (D1 `\` A) := aer_fit_sum_partition _ subA.
have eqb : s D1 = s B+s (D1 `\` B) := aer_fit_sum_partition _ subB.
have low : s (D1 `\` A) < e/2 := small.
have lowB : s (D1 `\` B) < e/2 by lra.
pose S (D : {fset I}) := \sum_(i <- D) a i*h i x.
have short : N (S D1-S B) < e/2.
  rewrite /S (aer_fit_sum_partition _ subB) addrAC subrr add0r.
  apply: le_lt_trans (@aer_fit_norm_finite_sum R I CR N gn _ _) _.
  under eq_bigr do rewrite complex_modulus_mul modulus mulr1.
  exact lowB.
have tri := real_seminorm_triangle gn.1 (aer_fit_synthesis x-S D1) (S D1-S B).
rewrite addrA subrK (real_seminorm_subtract gn.1 (aer_fit_synthesis x) (S D1)) in tri.
apply: le_lt_trans tri _; rewrite [e]splitr.
exact (ltrD over short).
Qed.
End FitSynthesis.
