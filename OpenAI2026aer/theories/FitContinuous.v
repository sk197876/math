(** OpenAI (2026), Lemma 7.1. Continuity of products and finite Fourier sums *)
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
From OpenAI2026aer Require Import FitPhase FitCurve.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.
Import numFieldTopology.Exports.

Section FitContinuous.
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


(** Source for [aer_fit_scalar_add]: blueprint eq:ce:inverse.
    The scalar continuity law will also be used on coordinates. *)
Lemma aer_fit_scalar_add (f g : R -> R) :
  sc f -> sc g -> sc (fun x => f x+g x).
Proof.
by move=> cf cg x; exact (@continuousD R R^o line f g x (cf x) (cg x)).
Qed.

(** Source for [aer_fit_scalar_difference]: blueprint
    eq:ce:inverse. Subtraction is continuous. *)
Lemma aer_fit_scalar_difference (f g : R -> R) :
  sc f -> sc g -> sc (fun x => f x-g x).
Proof.
by move=> cf cg x; exact (@continuousB R R^o line f g x (cf x) (cg x)).
Qed.

(** Source for [aer_fit_scalar_product]: blueprint eq:ce:inverse.
    Multiplication is continuous. *)
Lemma aer_fit_scalar_product (f g : R -> R) :
  sc f -> sc g -> sc (fun x => f x*g x).
Proof.
by move=> cf cg x; exact (@continuousM R line f g x (cf x) (cg x)).
Qed.

(** Source for [aer_fit_scalar_constant]: blueprint eq:ce:inverse.
    Every constant is continuous. *)
Lemma aer_fit_scalar_constant c0 : sc (fun _ => c0).
Proof. by move=> x; exact: cvg_cst. Qed.

(** Source for [aer_fit_continuous_embedded]: blueprint
    eq:ce:inverse. Regard a real curve as complex-valued. *)
Lemma aer_fit_continuous_embedded (f : R -> R) :
  sc f -> ct (fun x => emb (f x)).
Proof.
move=> cf; split.
- have same : (fun x => re (emb (f x))) = f by apply: funext=> x; rewrite re_embed.
  by rewrite same.
have same : (fun x => im (emb (f x))) = (fun _ => 0) by apply: funext=> x; rewrite im_embed.
by rewrite same; exact: aer_fit_scalar_constant.
Qed.

(** Source for [aer_fit_continuous_constant]: blueprint
    eq:ce:inverse. Both coordinates are constant. *)
Lemma aer_fit_continuous_constant z : ct (fun _ => z).
Proof. by split; exact: aer_fit_scalar_constant. Qed.

(** Source for [aer_fit_continuous_add]: blueprint eq:ce:inverse.
    Addition is continuous in the two coordinates. *)
Lemma aer_fit_continuous_add f g :
  ct f -> ct g -> ct (fun t => f t+g t).
Proof.
move=> [fr fi] [gr gi]; split.
- have same : (fun t => re (f t+g t)) = (fun t => re (f t)+re (g t))
    by apply: funext=> t; rewrite (complex_re_add law).
  rewrite same; exact (aer_fit_scalar_add fr gr).
have same : (fun t => im (f t+g t)) = (fun t => im (f t)+im (g t))
  by apply: funext=> t; rewrite (complex_im_add law).
rewrite same; exact (aer_fit_scalar_add fi gi).
Qed.

(** Source for [aer_fit_continuous_product]: blueprint
    eq:ce:inverse. The two coordinates of a product are sums
    and differences of products of real continuous functions. *)
Lemma aer_fit_continuous_product f g :
  ct f -> ct g -> ct (fun t => f t*g t).
Proof.
move=> [fr fi] [gr gi]; split.
- have same : (fun t => re (f t*g t)) =
      (fun t => re (f t)*re (g t)-im (f t)*im (g t))
    by apply: funext=> t; rewrite re_mul.
  rewrite same; exact (aer_fit_scalar_difference (aer_fit_scalar_product fr gr)
    (aer_fit_scalar_product fi gi)).
have same : (fun t => im (f t*g t)) =
    (fun t => re (f t)*im (g t)+im (f t)*re (g t))
  by apply: funext=> t; rewrite im_mul.
rewrite same; exact (aer_fit_scalar_add (aer_fit_scalar_product fr gi)
  (aer_fit_scalar_product fi gr)).
Qed.

(** Source for [aer_fit_continuous_difference]: blueprint
    eq:ce:inverse. Change the sign of the second function. *)
Lemma aer_fit_continuous_difference f g :
  ct f -> ct g -> ct (fun t => f t-g t).
Proof.
move=> cf cg.
have same : (fun t => f t-g t) = (fun t => f t+(-1)*g t)
  by apply: funext=> t; rewrite mulN1r.
rewrite same; exact (aer_fit_continuous_add cf
  (aer_fit_continuous_product (aer_fit_continuous_constant _) cg)).
Qed.

(** Source for [aer_fit_continuous_finite]: blueprint
    eq:ce:inverse. Every finite sum of continuous functions
    is continuous. *)
Lemma aer_fit_continuous_finite (J : choiceType) (A : {fset J}) (f : J -> R -> C) :
  (forall j, j \in A -> ct (f j)) ->
  ct (fun t => \sum_(j <- A) f j t).
Proof.
elim/fset1U_rect: A=> [|j A out ih] hx.
- have same : (fun t => \sum_(i <- fset0) f i t) = (fun _ => 0)
    by apply: funext=> t; rewrite big_seq_fset0.
  by rewrite same; exact: aer_fit_continuous_constant.
have same : (fun t => \sum_(i <- j |` A) f i t) = (fun t => f j t+ \sum_(i <- A) f i t)
  by apply: funext=> t; rewrite big_fsetU1.
rewrite same; apply: aer_fit_continuous_add (hx _ (fset1U1 _ _)) _.
apply: ih=> k ak; exact (hx k (fsubsetP (fsubsetU1 j A) k ak)).
Qed.
End FitContinuous.
