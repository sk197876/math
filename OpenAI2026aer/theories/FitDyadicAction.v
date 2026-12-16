(** OpenAI (2026), Lemma 7.1. Transferring the moment to the smaller of two overlapping cells *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitSynthesis FitCharacter FitLattice FitAction FitLaplacian FitPhase FitDyadicModes.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitDyadicAction.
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
Local Notation Q := ((m+2)%:Z).
Variable X : Type.
Variable A : (X -> C) -> C -> Prop.
Variable h : X -> E.
Hypothesis lin : aer_fit_linear_action A.
Local Notation control := (@aer_fit_control R X A).
Local Notation act := (@aer_fit_frequencies R m X A h).
Local Notation dbl := (@aer_fit_double_mode m).


(** Source for [aer_fit_pair_coordinates]: blueprint eq:ce:overlap.
    The two cells either have the same size or their radii
    differ by a factor two. *)
Definition aer_fit_pair_coordinates (g : X -> E) (z : E) :=
  (forall x, g x = z+h x) \/ (forall x, g x = z+(h x+h x)).

(** Source for [aer_fit_pair_action]: blueprint eq:ce:overlap.
    Use only the even modes of the larger chart when the
    second radius is half the first one. *)
Theorem aer_fit_pair_action d g z q a M :
  aer_fit_pair_coordinates g z -> act q a -> W (-d%:Z) a M ->
  exists b, aer_fit_frequencies A g q b /\ W (-d%:Z) b (2^+d*M).
Proof.
move=> rel freq ac.
have [_ _ scale0] := lin.
case: rel=> replace.
- exists (fun k => P (-k) z*a k); split.
  + move=> k.
    have same : (fun x => q x*P (-k) (g x)) =
        (fun x => P (-k) z*(q x*P (-k) (h x))).
      by apply: funext=> x; rewrite replace aer_fit_character_translation mulrCA.
    by rewrite same; apply: scale0; exact: freq.
  have pos := aer_fit_wiener_nonnegative ac.
  have low : 1 <= (2:R)^+d := ler_weXn2l (ler1n R 2) (leq0n d).
  have le : M <= 2^+d*M by rewrite -[M in leLHS]mul1r; exact (ler_wpM2r pos low).
  exact (aer_fit_wiener_order (le_refl _) le (aer_fit_shifted_series z ac)).
exists (fun k => P (-k) z*a (dbl k)); split; last exact (aer_fit_even_series z ac).
move=> k.
have same : (fun x => q x*P (-k) (g x)) =
    (fun x => P (-k) z*(q x*P (-(dbl k)) (h x))).
  by apply: funext=> x; rewrite replace !aer_fit_character_translation
    /dbl opprD aer_fit_character_frequency mulrCA.
by rewrite same; apply: scale0; exact: freq.
Qed.

(** Source for [aer_fit_pair_subtract]: blueprint eq:ce:overlap.
    Subtract the moments in a single coordinate system.
    Their common vertical component then cancels. *)
Theorem aer_fit_pair_subtract d g z q a M p b B :
  aer_fit_pair_coordinates g z -> act q a -> W (-d%:Z) a M ->
  aer_fit_frequencies A g p b -> W (-d%:Z) b B ->
  exists c, aer_fit_frequencies A g (fun x => q x-p x) c /\
    W (-d%:Z) c (2^+d*M+B).
Proof.
move=> relation qa ac pb bc.
have [r [qr rc]] := aer_fit_pair_action relation qa ac.
exists (fun k => r k-b k); split; last exact (aer_fit_wiener_subtract rc bc).
move=> k.
have same : (fun x => (q x-p x)*P (-k) (g x)) =
    (fun x => q x*P (-k) (g x)-p x*P (-k) (g x))
  by apply: funext=> x; rewrite mulrBl.
by rewrite same; exact (aer_fit_action_subtract lin (qr k) (pb k)).
Qed.
End FitDyadicAction.
