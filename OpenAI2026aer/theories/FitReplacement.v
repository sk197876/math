(** OpenAI (2026), Lemma 7.1. Returning to the true moments after smoothing *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitConjugate FitLaplacian FitResolvent FitStar FitAlgebraLaws FitIteration FitSecondOrder FitEllipticMap FitRealPart FitAssociative FitCommuting.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitReplacement.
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


(** Source for [aer_fit_real_multiplier]: blueprint ce:fit.
    Here the distribution is real, while the smooth
    multiplier may initially be complex. *)
Lemma aer_fit_real_multiplier v A :
  W `|t| v A -> star u = u ->
  Re (mul v u) = mul (Re v) u.
Proof.
move=> vc real; apply: funext=> k.
have one := aer_fit_multiply_sum k vc uc.
have two := aer_fit_multiply_sum k (aer_fit_conjugate_bound vc) uc.
have average := aer_fit_sum_left half (aer_fit_sum_add gn one two).
have bound := aer_fit_multiply_sum k (aer_fit_real_part_bound vc) uc.
have same : (fun i => Re v i*u (k-i)) =
    (fun i => half*(v i*u (k-i)+star v i*u (k-i)))
  by apply: funext=> i; rewrite /Re -mulrA mulrDl.
rewrite same in bound; rewrite /Re (aer_fit_conjugate_product vc uc) real.
exact (aer_fit_sum_unique gn average bound).
Qed.

(** Source for [aer_fit_real_residual]: blueprint ce:fit.
    Real projection preserves the weak error in the actual
    moments on a real cut-off. *)
Lemma aer_fit_real_residual v A M :
  W `|t| v A -> star z = z -> star u = u -> star h = h ->
  W t (mul z (sub h (mul v u))) M ->
  W t (mul z (sub h (mul (Re v) u))) M.
Proof.
move=> vc rz ru rh gap.
have bound := aer_fit_real_part_bound gap.
have delta := aer_fit_wiener_subtract hc (aer_fit_multiply_bound vc uc).
by rewrite (aer_fit_real_part_multiply zc delta rz) aer_fit_real_part_subtract
  (aer_fit_real_part_fixed rh) (aer_fit_real_multiplier vc ru) in bound.
Qed.

(** Source for [aer_fit_replacement]: blueprint ce:fit.
    Use the strong bound for the new displacement on the
    mass error, and the strong bound for the smooth mass on
    the weak error in the displacement. *)
Theorem aer_fit_replacement (a b v : coeff) A B D X Y M :
  W `|t| a A -> W t b B -> W `|t| v D ->
  W t (mul z (sub u a)) X ->
  W t (mul z (sub h (mul a b))) Y ->
  W t (mul z (sub b v)) M ->
  W t (mul z (sub h (mul v u))) (Y+A*M+D*X).
Proof.
move=> ac bc vc mass height close.
have low := ler_norm t.
have a0 := aer_fit_wiener_order low (le_refl _) ac.
have v0 := aer_fit_wiener_order low (le_refl _) vc.
have first := aer_fit_multiply_bound ac close.
have second := aer_fit_multiply_bound vc mass.
have total := aer_fit_wiener_subtract (aer_fit_wiener_add height first) second.
rewrite -(aer_fit_multiply_interchange zc ac (aer_fit_wiener_subtract bc v0))
  -(aer_fit_multiply_interchange zc vc (aer_fit_wiener_subtract uc a0))
  (aer_fit_multiply_subtract ac bc v0) (aer_fit_multiply_subtract vc uc a0) in total.
have one := aer_fit_multiply_bound ac bc.
have two := aer_fit_multiply_bound ac v0.
have three := aer_fit_multiply_bound vc uc.
have four := aer_fit_multiply_bound vc a0.
have same : sub h (mul v u) = sub (add (sub h (mul a b)) (sub (mul a b) (mul a v)))
    (sub (mul v u) (mul v a)).
  rewrite (aer_fit_multiply_commute (normr_ge0 _) vc ac).
  by apply: funext=> k; ring.
rewrite same (aer_fit_multiply_subtract zc (aer_fit_wiener_add (aer_fit_wiener_subtract hc one)
    (aer_fit_wiener_subtract one two)) (aer_fit_wiener_subtract three four))
  (aer_fit_multiply_add zc (aer_fit_wiener_subtract hc one)
    (aer_fit_wiener_subtract one two)).
exact total.
Qed.

(** Source for [aer_fit_replacement_corrected]: blueprint ce:fit.
    The nonlinear correction is small even in the multiplier
    norm and can therefore be charged to the full mass. *)
Theorem aer_fit_replacement_corrected v a A B M :
  W `|t| v A -> W `|t| a B ->
  W t (mul z (sub h (mul v u))) M ->
  W t (mul z (sub h (mul (add v a) u))) (M+Z*(B*U)).
Proof.
move=> vc ac prior.
have one := aer_fit_multiply_bound ac uc.
have two := aer_fit_multiply_bound vc uc.
have same : mul (add v a) u = add (mul v u) (mul a u).
  apply: funext=> k.
  have val := aer_fit_multiply_sum k (aer_fit_wiener_add vc ac) uc.
  have exact0 := aer_fit_sum_add gn (aer_fit_multiply_sum k vc uc) (aer_fit_multiply_sum k ac uc).
  have eqn : (fun i => (v i+a i)*u (k-i)) =
      (fun i => v i*u (k-i)+a i*u (k-i)) by apply: funext=> i; rewrite mulrDl.
  rewrite eqn in val; exact (aer_fit_sum_unique gn val exact0).
have diff : sub h (add (mul v u) (mul a u)) = sub (sub h (mul v u)) (mul a u)
  by apply: funext=> k; rewrite opprD addrA.
rewrite same diff (aer_fit_multiply_subtract zc (aer_fit_wiener_subtract hc two) one).
exact (aer_fit_wiener_subtract prior (aer_fit_multiply_bound zc one)).
Qed.
End FitReplacement.
