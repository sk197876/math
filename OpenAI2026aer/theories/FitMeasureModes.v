(** OpenAI (2026), Lemma 7.1. Symmetry and localisation of the projected Fourier coefficients *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitSynthesis FitCharacter FitLattice FitPhase FitAction RealIntegrals FitMeasure FitConjugate.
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

Section FitMeasureModes.
Variables (R : realType) (X : choiceType) (mu : set X -> \bar R).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation N := (@complex_modulus R).
Local Notation re := (@ComplexScalars.re R).
Local Notation im := (@ComplexScalars.im R).
Local Notation law := (ComplexScalars.laws R).
Local Notation c := (@aer_fit_complex R).
Hypothesis hm : is_measure mu.
Local Notation A := (@aer_fit_measure_action R X mu).
Local Notation scale := (@real_total_integral_scale R X mu hm).


(** Source for [aer_fit_measure_conjugate]: blueprint eq:ce:moment.
    Conjugating before integration negates the imaginary integral
    and leaves the real one unchanged. *)
Lemma aer_fit_measure_conjugate f a :
  A f a -> A (fun x => conjugate (f x)) (conjugate a).
Proof.
move=> [real imag]; split.
- have same : (fun x => re (conjugate (f x))) = (fun x => re (f x))
    by apply: funext=> x; rewrite re_conjugate.
  by rewrite same re_conjugate.
have same : (fun x => im (conjugate (f x))) = (fun x => -1*im (f x))
  by apply: funext=> x; rewrite im_conjugate mulN1r.
by rewrite same im_conjugate -[(-im a)]mulN1r; exact (scale _ imag).
Qed.

Variable m : nat.
Local Notation E := (R_n R m).
Local Notation L := {ffun 'I_m -> int}.
Local Notation P := (@aer_fit_character R m).
Local Notation V := (@aer_fit_function R m).
Local Notation W := (@aer_fit_wiener R m).
Local Notation Q := ((m+2)%:Z).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation star := (@aer_fit_conjugate R m).
Variable h : X -> E.
Local Notation act := (@aer_fit_frequencies R m X A h).

(** Source for [aer_fit_measure_modes_real]: blueprint eq:ce:moment.
    The moments of a real weight on opposite frequencies are
    complex conjugates. *)
Lemma aer_fit_measure_modes_real q a :
  act q a -> (forall x, conjugate (q x) = q x) -> star a = a.
Proof.
move=> freq real; apply: funext=> k.
have integral := aer_fit_measure_conjugate (freq (-k)).
have eqn : (fun x => conjugate (q x*P (- -k) (h x))) =
    (fun x => q x*P (-k) (h x)).
  by apply: funext=> x; rewrite opprK conjugate_mul real aer_fit_conjugate_character.
rewrite eqn in integral.
exact (aer_fit_measure_unique integral (freq k)).
Qed.

(** Source for [aer_fit_measure_localise]: blueprint eq:ce:moment.
    On a common chart, multiplication by a cutoff amounts
    to convolution of the Fourier coefficients. *)
Lemma aer_fit_measure_localise q a u b z B M :
  0 <= M -> aer_fit_control A q M -> act q a -> act u b ->
  W Q z B -> (forall x, u x = V z (h x)*q x) ->
  b = mul z a.
Proof.
move=> mp bound qa ub zc same; apply: funext=> k; symmetry.
apply: (@aer_fit_action_multiply R m X A h (aer_fit_measure_linear hm)
  q a z M B k _ mp bound qa zc).
have eqn : (fun x => V z (h x)*(q x*P (-k) (h x))) =
    (fun x => u x*P (-k) (h x))
  by apply: funext=> x; rewrite same mulrA.
by rewrite eqn; exact (ub k).
Qed.

(** Source for [aer_fit_measure_local_bound]: blueprint eq:ce:moment.
    Restriction to a smaller region costs only the fixed
    Wiener bound of the cutoff. *)
Theorem aer_fit_measure_local_bound q a u b z B M D :
  0 <= M -> aer_fit_control A q M -> act q a -> act u b ->
  W Q z B -> (forall x, u x = V z (h x)*q x) ->
  W (-Q) a D -> W (-Q) b (B*D).
Proof.
move=> mp bound qa ub zc same ac.
rewrite (aer_fit_measure_localise mp bound qa ub zc same).
have high : W `|-Q| z B by rewrite normrN ger0_norm.
exact (aer_fit_multiply_bound high ac).
Qed.
End FitMeasureModes.
