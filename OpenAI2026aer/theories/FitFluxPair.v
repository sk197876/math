(** OpenAI (2026), Lemma 7.1. Pairing the density flux with the displacement *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter
  FitEvaluation FitValueSum FitLaplacian FitLeibniz FitAlgebraLaws FitAssociative FitProductValues
  FitIteration FitResolvent.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitFluxPair.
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
Local Notation d := (@aer_fit_differentiate R m).
Local Notation base := ('I_m -> 'I_m -> coeff).
Local Notation M := (m%:R:R).
Variable J : finType.
Local Notation field := (J -> coeff).
Local Notation S := (@aer_fit_system R m J).
Local Notation Y := (#|J|%:R:R).
Variable Z : J -> J -> 'I_m -> coeff.
Variable b : field.
Local Notation term r i h := (mul (Z r h i) (b h)).
Local Notation shift r i k := (\sum_h term r i h k).
Local Notation cost A K := (A+A+Y*(K*A)).

(** Source for [aer_fit_flux_coefficient]: blueprint ce:fit.
    Place both mixed terms in the coefficient of a given
    component of the flux. *)
Definition aer_fit_flux_coefficient r i k :=
  d i (b r) k+d i (b r) k+shift r i k.
Local Notation mix := aer_fit_flux_coefficient.

(** Source for [aer_fit_flux_pair]: blueprint ce:fit.
    The flux itself need only be small in a negative order. *)
Definition aer_fit_flux_pair (f : 'I_m -> coeff) r k :=
  \sum_(i<m) mul (mix r i) (f i) k.
Local Notation pair := aer_fit_flux_pair.

Variables (t : int) (A K : R).
Hypotheses (tp : 0 <= t) (bc : S (t+1) b A)
  (zc : forall r h i, W t (Z r h i) K).

(** Source for [aer_fit_flux_coefficient_bound]: blueprint ce:fit.
    One derivative of the displacement suffices. *)
Lemma aer_fit_flux_coefficient_bound r i :
  W t (mix r i) (cost A K).
Proof.
have order : t <= t+1 by rewrite lerDl ler01.
have low h := aer_fit_wiener_order order (le_refl _) (bc h).
have db := aer_fit_differentiation_bound i (bc r).
exact (aer_fit_wiener_add (aer_fit_wiener_add db db)
  (@aer_fit_wiener_uniform_sum R m J t (fun h => term r i h) _
    (fun h => aer_fit_multiply_smooth tp (zc r h i) (low h)))).
Qed.

(** Source for [aer_fit_flux_coefficient_value]: blueprint ce:fit.
    Evaluate the coefficient by absolute summation. *)
Lemma aer_fit_flux_coefficient_value r i x :
  V (mix r i) x = V (d i (b r)) x+V (d i (b r)) x+
    \sum_h V (Z r h i) x*V (b h) x.
Proof.
have order : t <= t+1 by rewrite lerDl ler01.
have low h := aer_fit_wiener_order order (le_refl _) (bc h).
have db := aer_fit_differentiation_bound i (bc r).
have pr h := aer_fit_multiply_smooth tp (zc r h i) (low h).
have ss := @aer_fit_wiener_uniform_sum R m J t (fun h => term r i h) _ pr.
rewrite /mix (aer_fit_value_add x tp (aer_fit_wiener_add db db) ss)
  (aer_fit_value_add x tp db db)
  (@aer_fit_uniform_value_sum R m t tp J (fun h => term r i h) _ x pr).
by congr (_+_); apply: eq_bigr=> h _; exact (aer_fit_value_multiply x tp (zc r h i) (low h)).
Qed.

(** Source for [aer_fit_flux_pair_bound]: blueprint ce:fit.
    The estimate is bilinear in the positive norm of the
    displacement and the negative norm of the flux. *)
Lemma aer_fit_flux_pair_bound s (f : 'I_m -> coeff) D :
  `|s| <= t -> (forall i, W s (f i) D) ->
  S s (pair f) (M*(cost A K*D)).
Proof.
move=> le fc r.
have prod i := aer_fit_multiply_bound
  (aer_fit_wiener_order le (le_refl _) (aer_fit_flux_coefficient_bound r i))
  (fc i).
have sum0 := @aer_fit_wiener_uniform_sum R m [the finType of 'I_m] s
  (fun i => mul (mix r i) (f i)) _ prod.
by rewrite card_ord in sum0.
Qed.

(** Source for [aer_fit_flux_pair_value]: blueprint ce:fit.
    If the flux also has a finite positive norm then
    evaluation gives the mixed terms in the product rule. *)
Theorem aer_fit_flux_pair_value (f : 'I_m -> coeff) D r x :
  (forall i, W t (f i) D) ->
  V (pair f r) x =
    2*(\sum_(i<m) V (f i) x*V (d i (b r)) x)+
    (\sum_h \sum_(i<m) V (Z r h i) x*(V (f i) x*V (b h) x)).
Proof.
move=> fc.
have prod i := aer_fit_multiply_smooth tp (aer_fit_flux_coefficient_bound r i) (fc i).
rewrite /pair (@aer_fit_uniform_value_sum R m t tp [the finType of 'I_m]
  (fun i => mul (mix r i) (f i)) _ x prod) mulr_sumr [in RHS]exchange_big -big_split /=.
apply: eq_bigr=> i _.
rewrite (aer_fit_value_multiply x tp (aer_fit_flux_coefficient_bound r i) (fc i))
  aer_fit_flux_coefficient_value mulrDl mulr_suml.
congr (_+_); first by ring.
by apply: eq_bigr=> h _; ring.
Qed.
End FitFluxPair.
