(** OpenAI (2026), Lemma 7.1. Complex integrals of the projected moments *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitSynthesis FitCharacter FitLattice FitPhase FitAction RealIntegrals.
From Federer Require Import ComplexScalarCoordinateBounds MeasureUP MeasureBasic
  MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic
  LatticeL1ApproximationLaws.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMeasure.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation N := (@complex_modulus R).
Local Notation re := (@ComplexScalars.re R).
Local Notation im := (@ComplexScalars.im R).
Local Notation law := (ComplexScalars.laws R).
Local Notation c := (@aer_fit_complex R).
Local Notation int f a := (is_measure_integral mu (real_total_integrand f) a%:E).


(** Source for [aer_fit_measure_action]: blueprint ce:fit.
    Integrate the two coordinates separately. *)
Definition aer_fit_measure_action (f : X -> C) (a : C) :=
  int (fun x => re (f x)) (re a) /\ int (fun x => im (f x)) (im a).
Local Notation A := aer_fit_measure_action.

(** Source for [aer_fit_measure_unique]: blueprint ce:fit.
    Both coordinates are determined by the integrand. *)
Lemma aer_fit_measure_unique f a b : A f a -> A f b -> a = b.
Proof.
move=> [fr fi] [gr gi]; apply: coordinates_injective.
- exact (EFin_inj (measure_integral_unique fr gr)).
exact (EFin_inj (measure_integral_unique fi gi)).
Qed.

Hypothesis hm : is_measure mu.
Local Notation scale := (@real_total_integral_scale R X mu hm).
Local Notation plus := (@real_total_integral_add R X mu hm).
Local Notation minus := (@real_total_integral_subtract R X mu hm).

(** Source for [aer_fit_measure_linear]: blueprint ce:fit.
    Apply the scalar integral laws to the two coordinates
    of a sum or a scalar multiple. *)
Theorem aer_fit_measure_linear : aer_fit_linear_action A.
Proof.
split.
- by split; rewrite ?re_zero ?im_zero; exact (real_total_zero_integral hm).
- move=> f g a b [fr fi] [gr gi]; split.
  + have same : (fun x => re (f x+g x)) = (fun x => re (f x)+re (g x))
      by apply: funext=> x; rewrite (complex_re_add law).
    by rewrite same (complex_re_add law a b); exact (plus fr gr).
  have same : (fun x => im (f x+g x)) = (fun x => im (f x)+im (g x))
    by apply: funext=> x; rewrite (complex_im_add law).
  by rewrite same (complex_im_add law a b); exact (plus fi gi).
move=> z f a [fr fi]; split.
- have same : (fun x => re (z*f x)) = (fun x => re z*re (f x)-im z*im (f x))
    by apply: funext=> x; rewrite re_mul.
  by rewrite same (re_mul z a); exact (minus (scale _ fr) (scale _ fi)).
have same : (fun x => im (z*f x)) = (fun x => re z*im (f x)+im z*re (f x))
  by apply: funext=> x; rewrite im_mul.
by rewrite same (im_mul z a); exact (plus (scale _ fi) (scale _ fr)).
Qed.

(** Source for [aer_fit_measure_control]: blueprint ce:fit.
    An integrable upper bound for the weight gives the required
    estimate for the weighted integral. *)
Theorem aer_fit_measure_control (q : X -> C) (g : X -> R) M :
  int g M -> (forall x, N (q x) <= g x) -> aer_fit_control A q (2*M).
Proof.
move=> ig major f y d [fr fi] dp bound.
have dom x : N (f x) <= d*g x := le_trans (bound x) (ler_wpM2l dp (major x)).
have br : `|re y| <= d*M.
  apply: (aer_real_integral_bound hm fr ig)=> x.
  exact (le_trans (complex_modulus_real_part_bound _) (dom x)).
have bi : `|im y| <= d*M.
  apply: (aer_real_integral_bound hm fi ig)=> x.
  exact (le_trans (complex_modulus_imaginary_part_bound _) (dom x)).
have eqn : y = c (re y) (im y) := complex_decomposition law y.
rewrite [y in N y]eqn.
apply: le_trans (aer_fit_complex_bound _ _) _.
rewrite [d*(2*M)]mulrCA mulr_natl mulr2n.
exact (lerD br bi).
Qed.
End FitMeasure.
