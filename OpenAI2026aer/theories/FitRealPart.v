(** OpenAI (2026), Lemma 7.1. Taking real parts in a distributional equation *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitConjugate FitLaplacian FitResolvent FitStar FitAlgebraLaws FitIteration FitSecondOrder FitEllipticMap.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitRealPart.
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


(** Source for [aer_fit_real_part]: blueprint eq:ce:inverse.
    Projection onto real fields by the coefficient involution
    makes sense at negative as well as positive orders. *)
Definition aer_fit_real_part (a : coeff) (k : L) :=
  half*(a k+star a k).
Local Notation Re := aer_fit_real_part.

(** Source for [aer_fit_real_part_fixed]: blueprint eq:ce:inverse.
    Real fields are fixed by the projection. *)
Lemma aer_fit_real_part_fixed a : star a = a -> Re a = a.
Proof.
move=> fixed; apply: funext=> k.
have two : half+half = 1 by rewrite -rmorphD -splitr rmorph1.
by rewrite /Re fixed mulrDr -mulrDl two mul1r.
Qed.

(** Source for [aer_fit_real_part_real]: blueprint eq:ce:inverse.
    Each projected field is real. *)
Lemma aer_fit_real_part_real a : star (Re a) = Re a.
Proof.
by apply: funext=> k; rewrite /star /Re conjugate_scale conjugate_add
  /star opprK conjugateK addrC.
Qed.

(** Source for [aer_fit_real_part_bound]: blueprint eq:ce:inverse.
    The coefficient norm does not increase. *)
Lemma aer_fit_real_part_bound t a M : W t a M -> W t (Re a) M.
Proof.
move=> ac.
have le := aer_fit_wiener_scale half (aer_fit_wiener_add ac (aer_fit_conjugate_bound ac)).
have eqn : N half*(M+M) = M.
  rewrite complex_modulus_real (ger0_norm (ltac:(by rewrite divr_ge0) : (0:R) <= 1/2)).
  by rewrite mulrDr ![1/2*M]mulrC div1r -splitr.
by rewrite eqn in le.
Qed.

(** Source for [aer_fit_real_part_subtract]: blueprint eq:ce:inverse.
    Real parts are additive. *)
Lemma aer_fit_real_part_subtract a b :
  Re (fun k => a k-b k) = (fun k => Re a k-Re b k).
Proof.
by apply: funext=> k; rewrite /Re aer_fit_star_subtract; ring.
Qed.

(** Source for [aer_fit_real_part_sum]: blueprint eq:ce:inverse.
    Commute real parts with finite sums. *)
Lemma aer_fit_real_part_sum (I : finType) (a : I -> coeff) :
  Re (fun k => \sum_i a i k) = (fun k => \sum_i Re (a i) k).
Proof.
by apply: funext=> k; rewrite /Re aer_fit_star_sum -big_split /= mulr_sumr.
Qed.

(** Source for [aer_fit_real_part_multiply]: blueprint eq:ce:inverse.
    The multiplier is real. The other factor may be a
    distribution of negative order. *)
Lemma aer_fit_real_part_multiply t a b A B :
  W `|t| a A -> W t b B -> star a = a -> Re (mul a b) = mul a (Re b).
Proof.
move=> ac bc fixed.
have cc := aer_fit_conjugate_bound bc.
rewrite /Re (aer_fit_multiply_scale _ ac (aer_fit_wiener_add bc cc))
  (aer_fit_multiply_add ac bc cc) (aer_fit_conjugate_product ac bc) fixed.
by [].
Qed.

(** Source for [aer_fit_star_partial]: blueprint eq:ce:inverse.
    Each optional derivative commutes with the involution. *)
Lemma aer_fit_star_partial i a :
  star (part i a) = part i (star a).
Proof. by case: i=> [i|] //; exact: aer_fit_star_derivative. Qed.

(** Source for [aer_fit_real_part_partial]: blueprint eq:ce:inverse.
    The real part commutes with each partial derivative. *)
Lemma aer_fit_real_part_partial i a :
  Re (part i a) = part i (Re a).
Proof.
case: i=> [i|] //; apply: funext=> k.
by rewrite /Re /part aer_fit_star_derivative /d; ring.
Qed.

(** Source for [aer_fit_real_part_laplacian]: blueprint eq:ce:inverse.
    The Laplacian is real at every signed order. *)
Lemma aer_fit_real_part_laplacian a : Re (lap a) = lap (Re a).
Proof.
by apply: funext=> k; rewrite /Re aer_fit_star_laplacian
  !aer_fit_laplacian_multiplier /Re; ring.
Qed.
End FitRealPart.
