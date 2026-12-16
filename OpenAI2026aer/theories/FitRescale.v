(** OpenAI (2026), Lemma 7.1. Localisation after a translation and a contraction *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitResolvent FitBox FitMonomial FitDilation
  FitEvaluation FitTransform.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitRescale.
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
Local Notation wave := (@aer_fit_wave R m).
Local Notation cube := (@aer_fit_cube R m).
Variables (d : nat) (v : E -> C) (M : R).
Hypotheses (mp : 0 <= M)
  (cut : forall z : E, (forall i, `|z i| <= 1) -> exists a,
      W d%:Z a M /\ forall x, cube x -> V a x = v x*wave z x).

(** Source for [aer_fit_rescale]: blueprint eq:ce:inverse.
    Sum the contracted and localised modes at their original
    order, with a bound independent of the translation and scale. *)
Theorem aer_fit_rescale (a : coeff) A y (s : R) :
  W d%:Z a A -> `|s| <= 1 ->
  exists b, W d%:Z b (A*M) /\
    forall x, cube x -> V b x = v x*V a (y+s *: x).
Proof.
move=> ac small.
have [h hc] := choice (@aer_fit_dilation_column R m s small d v M mp cut).
pose z k := a k*P k y.
pose u k i := z k*h k i.
pose c k := w d%:Z k*N (a k)*M.
have budget (B : {fset L}) : (\sum_(k <- B) c k) <= A*M.
  by rewrite /c -mulr_suml; exact (ler_wpM2r mp (ac B)).
have columns k : W d%:Z (u k) (c k).
  have bd := aer_fit_wiener_scale (z k) (hc k).1.
  by rewrite /z complex_modulus_mul aer_fit_character_modulus mulr1 mulrA
    [N _*_]mulrC in bd.
have tp : (0:int) <= d%:Z by [].
have [b [bc total]] := @aer_fit_transform_value R m d%:Z c u (A*M)
  columns budget tp.
exists b; split=> // x cx.
have one := total x.
have two := aer_fit_sum_left (v x) (aer_fit_function_sum (y+s *: x) tp ac).
have same : (fun k => V (u k) x) = (fun k => v x*(a k*P k (y+s *: x))).
  apply: funext=> k.
  rewrite /u (aer_fit_value_scale _ _ tp (hc k).1) ((hc k).2 x cx)
    /z aer_fit_character_translation.
  by ring.
rewrite same in one.
exact (aer_fit_sum_unique gn one two).
Qed.

(** Source for [aer_fit_cutoff_coefficients]: blueprint eq:ce:inverse.
    The local multiplier itself is obtained at zero frequency. *)
Theorem aer_fit_cutoff_coefficients :
  exists b, W d%:Z b M /\ forall x, cube x -> V b x = v x.
Proof.
have pos i : `|(0:E) i| <= 1 by rewrite ffunE normr0 ler01.
have [b [bc hit]] := @cut 0 pos.
exists b; split=> // x cx.
rewrite (hit x cx) /wave big1 ?aer_fit_phase_zero ?mulr1 //.
by move=> i _; rewrite ffunE mul0r.
Qed.
End FitRescale.
