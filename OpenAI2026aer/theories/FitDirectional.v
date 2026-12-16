(** OpenAI (2026), Lemma 7.1. Directional multipliers at positive and negative orders *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian FitIncrement.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric FiniteCoordinates.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitDirectional.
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

(** Source for [aer_fit_directional]: blueprint eq:ce:inverse.
    The directional multiplier acts on a distribution even
    when its series does not converge pointwise. *)
Definition aer_fit_directional (h : E) (a : coeff) (k : L) :=
  emb (freq k h)*ii*a k.
Local Notation D := aer_fit_directional.

(** Source for [aer_fit_directional_bound]: blueprint eq:ce:inverse.
    Differentiation costs one order and the length of the vector. *)
Lemma aer_fit_directional_bound t a A h :
  W (t+1) a A -> W t (D h a) (NO h*A).
Proof.
move=> ac.
apply: (@aer_fit_wiener_multiplier R m (t+1) t a (D h a) A (NO h)
  (inner_norm_nonnegative ip _) ac)=> k.
rewrite /D !complex_modulus_mul complex_modulus_real aer_fit_imaginary_modulus
  mulr1 aer_fit_weight_add.
apply: le_trans (ler_wpM2l (ltW (wp _ _)) (ler_wpM2r (complex_modulus_ge0 _)
  (@aer_fit_frequency_linear R m k h))) _.
have eqn : w t k*(F k*NO h*N (a k)) = NO h*(w t k*w 1 k*N (a k)).
  have one : w 1 k = F k by change (F k^+1 = F k); rewrite expr1.
  by rewrite one; ring.
by rewrite eqn.
Qed.

(** Source for [aer_fit_directional_value]: blueprint eq:ce:inverse.
    At order one the directional series evaluates to the
    corresponding linear combination of the partial series. *)
Lemma aer_fit_directional_value a A h x :
  W 1 a A -> V (D h a) x = dir a x h.
Proof.
move=> ac.
have one := aer_fit_function_sum x (le_refl 0)
  (@aer_fit_directional_bound 0 a A h ac).
have two := @aer_fit_direction_sum R m a A x h ac.
have same : (fun k => D h a k*P k x) =
    (fun k => a k*P k x*(emb (freq k h)*ii)).
  by apply: funext=> k; rewrite /D; ring.
rewrite same in one.
exact (aer_fit_sum_unique gn one two).
Qed.

(** Source for [aer_fit_directional_linear]: blueprint
    eq:ce:inverse. Evaluation is real linear in the direction. *)
Lemma aer_fit_directional_linear a x (s : R) h g :
  dir a x (s *: h+g) = emb s*dir a x h+dir a x g.
Proof.
rewrite /dir mulr_sumr -big_split /=.
apply: eq_bigr=> i _; rewrite !ffunE.
change (emb (s*h i+g i)*V (d i a) x =
  emb s*(emb (h i)*V (d i a) x)+emb (g i)*V (d i a) x).
by rewrite rmorphD rmorphM mulrDl mulrA.
Qed.

(** Source for [aer_fit_directional_basis]: blueprint eq:ce:inverse.
    On a coordinate vector the multiplier is the partial derivative. *)
Lemma aer_fit_directional_basis a x i :
  dir a x (@coordinate_basis R m i) = V (d i a) x.
Proof.
rewrite /dir (bigD1 i) //= /coordinate_basis ffunE eqxx rmorph1 mul1r.
rewrite [X in _+X]big1 ?addr0 //.
by move=> j ne; rewrite ffunE (negbTE ne) rmorph0 mul0r.
Qed.
End FitDirectional.
