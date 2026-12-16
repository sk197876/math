(** OpenAI (2026), Lemma 7.1. The equation of the field after interior regularisation *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitLeibniz FitSecondOrder FitCommuting FitProductRule FitRows FitAbsorb FitLocality.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitInnerEquation.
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
Local Notation d := (@aer_fit_differentiate R m).
Local Notation idx := (option 'I_m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation D := (@aer_fit_partial R m).
Local Notation dc := (@aer_fit_on_cutoff R m).
Local Notation U := (@aer_fit_first_commutator R m).
Local Notation V := (@aer_fit_second_commutator R m).
Local Notation sq z := (mul z z).
Local Notation fourth z := (sq (sq z)).
Variables (J : Type) (I : finType).
Local Notation S := (@aer_fit_system R m J).
Variables (source : J -> I -> J) (p q : J -> I -> idx) (c : J -> I -> coeff).
Local Notation P := (@aer_fit_second_order R m J I source p q c).
Local Notation cut := (@aer_fit_cut_system R m J).
Local Notation sub a f := (fun j k => a j k-f j k).

(** Source for [aer_fit_inner_equation]: blueprint eq:ce:inverse.
    On a smaller cut-off, the regularised field obeys the
    original equation. The fourth power comes from applying
    distributional locality twice. *)
Theorem aer_fit_inner_equation t n z b a Z B A eps :
  W (`|t|+2) z Z -> W (`|t|+2) b B ->
  S (t+2) a A -> (forall j r, W `|t| (c j r) eps) ->
  mul z b = z -> (forall j, mul b (P a j) = zero) ->
  forall j, mul (fourth z) (P (iter n (cut b) a) j) = zero.
Proof.
move=> zc bc ac cc inside original.
have low : `|t| <= `|t|+2 by rewrite lerDl.
have high : `|t+2| <= `|t|+2.
  have pp : (0:int) <= 2 by [].
  by have := ler_normD t 2; rewrite (ger0_norm pp).
have z0 := aer_fit_wiener_order low (le_refl _) zc.
have z1 := aer_fit_wiener_order high (le_refl _) zc.
have b0 := aer_fit_wiener_order low (le_refl _) bc.
have b1 := aer_fit_wiener_order high (le_refl _) bc.
pose f := iter n (cut b) a.
have [fc hit] := @aer_fit_absorb_powers R m (t+2) z Z z1 J n b a B A b1 inside ac.
have diff j := aer_fit_wiener_subtract (fc j) (ac j).
have eqn j : mul z (sub f a j) = zero.
  have id : mul z (f j) = mul z (a j) := congr1 (fun g => g j) hit.
  rewrite (aer_fit_multiply_subtract z1 (fc j) (ac j)) id.
  by apply: funext=> k; rewrite subrr.
have vanish := @aer_fit_system_local R m J I source p q c t z (sub f a)
  Z _ eps zc diff cc eqn.
have left := @aer_fit_second_bound R m J I source p q c t eps cc f _ fc.
have right := @aer_fit_second_bound R m J I source p q c t eps cc a _ ac.
have law := @aer_fit_second_subtract R m J I source p q c t eps cc f a _ _ fc ac.
have square := aer_fit_multiply_smooth (normr_ge0 _) z0 z0.
have full := aer_fit_multiply_smooth (normr_ge0 _) square square.
move=> j.
have v1 := aer_fit_absorb_zero z0 b0 inside (right j) (original j).
have v2 := aer_fit_square_vanish z0 (right j) v1.
have v4 := aer_fit_square_vanish square (right j) v2.
have id := vanish j.
rewrite law (aer_fit_multiply_subtract full (left j) (right j)) v4 in id.
apply: funext=> k.
by have := congr1 (fun g => g k) id; rewrite subr0.
Qed.
End FitInnerEquation.
