(** OpenAI (2026), Lemma 7.1. Real second-order systems at signed Fourier orders *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitConjugate FitLaplacian FitResolvent FitStar FitAlgebraLaws FitIteration FitSecondOrder FitEllipticMap
  FitRealPart FitRealIteration.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitRealOperator.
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
Variables (J : Type) (I : finType).
Local Notation field := (J -> coeff).
Local Notation S := (@aer_fit_system R m J).
Local Notation real := (@aer_fit_real_system R m J).
Variables (source : J -> I -> J) (p q : J -> I -> idx) (c : J -> I -> coeff).
Local Notation P := (@aer_fit_elliptic R m J I source p q c).
Local Notation row a j r := (part (p j r) (part (q j r) (a (source j r)))).
Local Notation Re := (@aer_fit_real_part R m).
Local Notation avg a := (fun j => Re (a j)).
Local Notation diff a b := (fun j k => a j k-b j k).
Local Notation cut v a := (fun j => mul v (a j)).
Variable t : int.
Variable K : R.
Hypotheses (cc : forall j r, W `|t| (c j r) K)
  (rc : forall j r, star (c j r) = c j r).


(** Source for [aer_fit_real_operator]: blueprint eq:ce:inverse.
    A second-order operator with real coefficients sends
    real distributions to real distributions. *)
Lemma aer_fit_real_operator f A :
  S (t+2) f A -> real f -> real (P f).
Proof.
move=> fc fixed j.
rewrite /P /aer_fit_second_order aer_fit_star_add aer_fit_star_laplacian (fixed j)
  (aer_fit_star_sum (fun r => mul (c j r) (row f j r))).
apply: funext=> k; congr (_+_); apply: eq_bigr=> r _.
have bound := aer_fit_partial_pair (p j r) (q j r) (fc (source j r)).
by rewrite (aer_fit_conjugate_product (cc j r) bound) (rc j r)
  !aer_fit_star_partial (fixed _).
Qed.

(** Source for [aer_fit_average_operator]: blueprint eq:ce:inverse.
    The solution projected onto real fields still solves
    the homogeneous equation. *)
Lemma aer_fit_average_operator f A :
  S (t+2) f A -> P (avg f) = avg (P f).
Proof.
move=> fc; apply: funext=> j; apply: funext=> k.
rewrite /P /aer_fit_second_order /Re aer_fit_star_add aer_fit_star_laplacian
  (aer_fit_star_sum (fun r => mul (c j r) (row f j r))).
have one := congr1 (fun z => z k) (@aer_fit_real_part_laplacian R m (f j)).
have terms :
    (\sum_r mul (c j r) (row (avg f) j r) k) =
    Re (fun h => \sum_r mul (c j r) (row f j r) h) k.
  rewrite (aer_fit_real_part_sum (fun r => mul (c j r) (row f j r))).
  apply: eq_bigr=> r _.
  have bound := aer_fit_partial_pair (p j r) (q j r) (fc (source j r)).
  by rewrite (aer_fit_real_part_multiply (cc j r) bound (rc j r))
    !aer_fit_real_part_partial.
rewrite terms -one /Re aer_fit_star_laplacian
  (aer_fit_star_sum (fun r => mul (c j r) (row f j r))).
by ring.
Qed.

(** Source for [aer_fit_average_local]: blueprint eq:ce:inverse.
    A real localising cut-off preserves the error after
    projection onto the real fields. *)
Lemma aer_fit_average_local v f a V0 F A M :
  W `|t| v V0 -> star v = v -> S t f F -> S t a A -> real a ->
  S t (cut v (diff a f)) M -> S t (cut v (diff a (avg f))) M.
Proof.
move=> vc vr fc ac ar err j.
have bound := aer_fit_real_part_bound (err j).
by rewrite (aer_fit_real_part_multiply vc (aer_fit_wiener_subtract (ac j) (fc j)) vr)
  aer_fit_real_part_subtract (aer_fit_real_part_fixed (ar j)) in bound.
Qed.

(** Source for [aer_fit_average_vanish]: blueprint eq:ce:inverse.
    On a real cut-off the homogeneous equation passes to
    the real part before restriction to the physical ball. *)
Lemma aer_fit_average_vanish v f V0 F :
  W `|t| v V0 -> star v = v -> S (t+2) f F ->
  S t (P f) (m%:R*F+#|I|%:R*K*F) ->
  (forall j, mul v (P f j) = zero) ->
  forall j, mul v (P (avg f) j) = zero.
Proof.
move=> vc vr fc pc off j.
rewrite (aer_fit_average_operator fc) -(aer_fit_real_part_multiply vc (pc j) vr)
  off.
exact (aer_fit_real_part_fixed (@aer_fit_star_zero R m)).
Qed.
End FitRealOperator.
