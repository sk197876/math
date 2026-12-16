(** OpenAI (2026), Lemma 7.1. Finite systems and scalar cut-offs *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitAlgebraLaws FitAssociative
  FitCommuting FitIteration FitCommutator.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitRows.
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

Variables (J : Type) (I : finType).
Local Notation field := (J -> coeff).
Local Notation terms := (J -> I -> coeff).
Local Notation S := (@aer_fit_system R m J).
Local Notation mix := (@aer_fit_combination R m J).

(** Source for [aer_fit_cut_system]: blueprint eq:ce:inverse.
    Multiply every coordinate by the same cut-off. *)
Definition aer_fit_cut_system (b : coeff) (a : field) : field :=
  fun j => mul b (a j).
Local Notation cut := aer_fit_cut_system.

(** Source for [aer_fit_cut_system_bound]: blueprint eq:ce:inverse.
    No factor for the number of components is needed in the
    coordinatewise bound. *)
Lemma aer_fit_cut_system_bound t b a K A :
  W `|t| b K -> S t a A -> S t (cut b a) (K*A).
Proof. by move=> bc ac j; exact (aer_fit_multiply_bound bc (ac j)). Qed.

(** Source for [aer_fit_cut_combination]: blueprint eq:ce:inverse.
    A cut-off commutes with the linear combination appearing
    in the second-order commutator formula. *)
Lemma aer_fit_cut_combination p q t b f g K A D :
  W `|t| b K -> S t f A -> S t g D ->
  cut b (mix p q f g) = mix p q (cut b f) (cut b g).
Proof.
move=> bc fc gc; apply: funext=> j.
have first := aer_fit_wiener_scale (p%:R:C) (fc j).
have second := aer_fit_wiener_scale (q%:R:C) (gc j).
by rewrite /cut /mix (aer_fit_multiply_subtract bc first second)
  (aer_fit_multiply_scale _ bc (fc j)) (aer_fit_multiply_scale _ bc (gc j)).
Qed.

(** Source for [aer_fit_rows]: blueprint eq:ce:inverse.
    In each equation sum the products of coefficients and
    components indexed by the terms in that equation. *)
Definition aer_fit_rows (c f : terms) : field :=
  fun j k => \sum_r mul (c j r) (f j r) k.
Local Notation rows := aer_fit_rows.

Variables (t : int) (c : terms) (eps : R).
Hypothesis smooth : forall j r, W `|t| (c j r) eps.

(** Source for [aer_fit_rows_bound]: blueprint eq:ce:inverse.
    Use the bound on each coefficient once. *)
Lemma aer_fit_rows_bound (f : terms) A :
  (forall j r, W t (f j r) A) ->
  S t (rows c f) (#|I|%:R*eps*A).
Proof.
move=> fc j; rewrite -mulrA.
apply: (@aer_fit_wiener_uniform_sum R m I t
  (fun r => mul (c j r) (f j r)) (eps*A))=> r.
exact (aer_fit_multiply_bound (smooth j r) (fc j r)).
Qed.

Variables (b : coeff) (K : R).
Hypothesis bc : W `|t| b K.
Local Notation B := (cut b).

(** Source for [aer_fit_rows_commute]: blueprint eq:ce:inverse.
    Coefficient multiplication and the finite sum commute with
    a common scalar cut-off. *)
Lemma aer_fit_rows_commute (f : terms) A :
  (forall j r, W t (f j r) A) ->
  B (rows c f) = rows c (fun j r => mul b (f j r)).
Proof.
move=> fc; apply: funext=> j.
have bd r := aer_fit_multiply_bound (smooth j r) (fc j r).
rewrite /cut /rows (@aer_fit_multiply_finite R m I
  (fun r => mul (c j r) (f j r)) (fun _ => eps*A) t b K bc bd).
apply: funext=> k; apply: eq_bigr=> r _.
by rewrite (aer_fit_multiply_interchange bc (smooth j r) (fc j r)).
Qed.

(** Source for [aer_fit_rows_identity]: blueprint eq:ce:inverse.
    The commutator with the full system is the sum of the
    commutators with its differential terms. *)
Lemma aer_fit_rows_identity (f g h : terms) A D :
  (forall j r, W t (g j r) A) -> (forall j r, W t (h j r) D) ->
  (forall j r, f j r = (fun k => mul b (g j r) k+h j r k)) ->
  rows c f = (fun j k => B (rows c g) j k+rows c h j k).
Proof.
move=> gc hc eqn.
rewrite (aer_fit_rows_commute gc); apply: funext=> j; apply: funext=> k.
rewrite /rows -big_split /=; apply: eq_bigr=> r _.
by rewrite (eqn j r) (aer_fit_multiply_add (smooth j r)
  (aer_fit_multiply_bound bc (gc j r)) (hc j r)).
Qed.
End FitRows.
