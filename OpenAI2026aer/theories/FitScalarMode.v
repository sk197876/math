(** OpenAI (2026), Lemma 7.1. Real scalar variations from the Fourier series *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian FitIncrement FitDirectional.
From Federer Require Import FiniteCoordinates ComplexScalarCoordinateBounds Hom NormDifferentialUP
  NormDifferentialLocal NormClassOneUP NormRegularity NormPartialDerivative
  CoordinateClassSuccessor.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric.
From Federer Require Import GrassmannAbbreviations HilbertFormCompactness.
From OpenAI2026aer Require Import FitSmooth FitEvaluation FitLeibniz.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitScalarMode.
Variables (R : realType) (m : nat).
Local Notation L := {ffun 'I_m -> int}.
Local Notation nu k i := (((k : L) i)%:~R : R).
Local Notation F := (@aer_fit_frequency R m).
Local Notation w := (@aer_fit_weight R m).
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation CR := (restricted_space emb C^o).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation gn := (@complex_modulus_real_norm R).
Local Notation wp := (@aer_fit_weight_positive R m).
Local Notation coeff := (L -> C).

Local Notation W := (@aer_fit_wiener R m).
Local Notation complete := (@complex_scalar_norm_complete R).
Local Notation sum := (@aer_fit_sum R _ CR N).
Local Notation mul := (@aer_fit_multiply R m).
Local Notation E := (R_n R m).
Local Notation P := (@aer_fit_character R m).
Local Notation V := (@aer_fit_function R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation NO := (inner_norm ip).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation phase := (@aer_fit_phase R).
Local Notation freq k h := (\sum_(i<m) nu k i*(h : E) i).
Local Notation dir := (@aer_fit_direction R m).
Local Notation re := (@ComplexScalars.re R).
Local Notation law := (ComplexScalars.laws R).
Local Notation gE := (inner_norm_real_norm ip).
Local Notation D := (@aer_fit_directional R m).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation ds := (@has_norm_differential R E R^o NO abs setT).


(** Source for [aer_fit_scalar_test]: blueprint eq:ce:moment.
    A complex multiple recovers the real and imaginary parts
    separately. Both tests have the same frequency derivative. *)
Definition aer_fit_scalar_test (z : C) a x := re (z*V a x).
Local Notation test := aer_fit_scalar_test.

(** Source for [aer_fit_scalar_representation]: blueprint eq:ce:moment.
    Realise the test as a scalar field with range direction one. *)
Lemma aer_fit_scalar_representation z a A :
  W 3 a A ->
  test z a = @aer_fit_real_field R m R^o 1 (fun k => z*a k).
Proof.
move=> ac; apply: funext=> x.
change (re (z*V a x) = re (V (fun k => z*a k) x)*1).
by rewrite (@aer_fit_value_scale R m 3 z a A x (ltac:(by [])) ac) mulr1.
Qed.

(** Source for [aer_fit_scalar_class]: blueprint eq:ce:moment.
    Three orders in the Fourier norm give a class one test. *)
Lemma aer_fit_scalar_class z a A :
  W 3 a A -> norm_class gE GA setT (test z a) 1%N.
Proof.
move=> ac; rewrite (aer_fit_scalar_representation z ac).
have unit : `|1 : R| <= 1 by rewrite normr1.
exact (@aer_fit_real_smooth R m R^o abs GA 1 unit 1 _ _
  (aer_fit_wiener_scale z ac)).
Qed.

(** Source for [aer_fit_scalar_differential]: blueprint eq:ce:moment.
    Keep the real part outside the entire directional derivative. *)
Theorem aer_fit_scalar_differential z a A :
  W 3 a A -> exists F : E -> Hom E R^o, forall x,
    ds (test z a) x (F x) /\ forall h, F x h = re (z*dir a x h).
Proof.
move=> ac.
have unit : `|1 : R| <= 1 by rewrite normr1.
have ac1 : W 1 a A by exact (@aer_fit_wiener_order R m 3 1 _ _ _ (ltac:(by [])) (le_refl _) ac).
have high : W 2 (fun k => z*a k) (N z*A) by
  exact (@aer_fit_wiener_order R m 3 2 _ _ _ (ltac:(by [])) (le_refl _)
    (aer_fit_wiener_scale z ac)).
have each x := @aer_fit_real_differential R m R^o abs GA 1 unit _ _ x high.
have [F df] := choice each.
exists F=> x; have [diff val] := df x.
split; first by rewrite (aer_fit_scalar_representation z ac).
move=> h; rewrite val.
have same : D h (fun k => z*a k) = (fun k => z*D h a k)
  by apply: funext=> k; rewrite /D mulrCA.
change (re (V (D h (fun k => z*a k)) x)*1 = re (z*dir a x h)).
by rewrite same mulr1 (aer_fit_value_scale z x (le_refl 0)
  (@aer_fit_directional_bound R m 0 a A h ac1)) (aer_fit_directional_value h x ac1).
Qed.
End FitScalarMode.
