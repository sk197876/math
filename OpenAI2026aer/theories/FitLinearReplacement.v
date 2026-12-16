(** OpenAI (2026), Lemma 7.1. The real and nonlinear corrections to the first moment *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitConjugate FitLaplacian FitResolvent FitStar FitAlgebraLaws FitIteration FitSecondOrder FitEllipticMap FitRealPart FitAssociative FitCommuting.
From Federer Require Import GrassmannAbbreviations.
From OpenAI2026aer Require Import FitReplacement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitLinearReplacement.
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
Local Notation star := (@aer_fit_conjugate R m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation lap := (@aer_fit_laplacian R m).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation aug := (@aer_fit_augmented R m).
Local Notation inv := (@aer_fit_resolvent R m).
Local Notation idx := (option 'I_m).
Local Notation part := (@aer_fit_partial R m).
Local Notation half := (emb (1/2)).

Local Notation Re := (@aer_fit_real_part R m).
Local Notation sub a b := (fun k => a k-b k).
Local Notation add a b := (fun k => a k+b k).
Variable t : int.
Variables (z u h : coeff) (Z U H : R).
Hypotheses (zc : W `|t| z Z) (uc : W t u U) (hc : W t h H).


(** Source for [aer_fit_quotient_local]: blueprint eq:ce:moment.
    The local reciprocal turns the smoothed first moment
    into a smooth displacement. *)
Lemma aer_fit_quotient_local (a b e : coeff) A B D :
  W `|t| a A -> W t b B -> W `|t| e D ->
  mul z (mul a e) = z ->
  mul z (mul a (mul e b)) = mul z b.
Proof.
move=> ac bc ec inverse.
have ae := aer_fit_multiply_smooth (normr_ge0 _) ac ec.
have same : mul a (mul e b) = mul (mul a e) b
  by apply: funext=> k; exact (aer_fit_multiply_associative ac ec bc k).
by rewrite same; apply: funext=> k; rewrite (aer_fit_multiply_associative zc ae bc) inverse.
Qed.

(** Source for [aer_fit_updated_moment]: blueprint eq:ce:moment.
    The two weak approximation errors, the error in the
    linearised displacement and the nonlinear correction all
    contribute at second order. *)
Theorem aer_fit_updated_moment (a b e v w0 : coeff) A B D P X Y J K amp :
  W `|t| a A -> W t b B -> W `|t| e D -> W `|t| v (P*amp) ->
  W `|t| w0 (K*amp^+2) ->
  star z = z -> star u = u -> star h = h -> mul z (mul a e) = z ->
  W t (mul z (sub u a)) (Z*X*amp) ->
  W t (mul z (sub h b)) (Z*Y*amp^+2) ->
  W t (mul z (sub (mul e b) v)) (Z*J*amp^+2) ->
  W t (mul z (sub h (mul (add (Re v) w0) u)))
    (Z*(Y+A*J+P*X+K*U)*amp^+2).
Proof.
move=> ac bc ec vc wc rz ru rh inverse mass height close.
have local := aer_fit_quotient_local ac bc ec inverse.
have dis := aer_fit_multiply_bound ec bc.
have exact0 : W t (mul z (sub h (mul a (mul e b)))) (Z*Y*amp^+2).
  by rewrite (aer_fit_multiply_subtract zc hc (aer_fit_multiply_bound ac dis)) local
    -(aer_fit_multiply_subtract zc hc bc).
have estimate := aer_fit_replacement zc uc hc ac dis vc mass exact0 close.
have actual := aer_fit_real_residual zc uc hc vc rz ru rh estimate.
have final := aer_fit_replacement_corrected zc uc hc (aer_fit_real_part_bound vc) wc actual.
have same : Z*Y*amp^+2+A*(Z*J*amp^+2)+P*amp*(Z*X*amp)+Z*(K*amp^+2*U) =
    Z*(Y+A*J+P*X+K*U)*amp^+2 by ring.
by rewrite same in final.
Qed.
End FitLinearReplacement.
