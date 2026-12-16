(** OpenAI (2026), Lemma 7.1. Fourier coefficients of bounded actions *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitSynthesis FitCharacter FitLattice.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitAction.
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


(** Source for [aer_fit_linear_action]: blueprint eq:ce:inverse.
    The values of the integral are specified only on its domain. *)
Definition aer_fit_linear_action :=
  [ /\ A (fun _ => 0) 0,
    forall f g a b, A f a -> A g b -> A (fun x => f x+g x) (a+b) &
    forall (z : C) f a, A f a -> A (fun x => z*f x) (z*a) ].

(** Source for [aer_fit_control]: blueprint ce:fit.
    The number [M] bounds the variation after multiplication
    by the weight [q]. *)
Definition aer_fit_control (q : X -> C) (M : R) :=
  forall f y d, A f y -> 0 <= d ->
    (forall x, N (f x) <= d*N (q x)) -> N y <= d*M.

Variable h : X -> E.

(** Source for [aer_fit_frequencies]: blueprint eq:ce:inverse.
    Push the weighted integral forward by the base coordinates
    and test it against the negative frequencies. *)
Definition aer_fit_frequencies (q : X -> C) (a : coeff) :=
  forall k, A (fun x => q x*P (-k) (h x)) (a k).

(** Source for [aer_fit_frequency_bound]: blueprint ce:fit.
    Each coefficient is bounded by the variation. The lattice
    estimate then gives a bound in a fixed negative order. *)
Lemma aer_fit_frequency_bound q a M :
  0 <= M -> aer_fit_control q M -> aer_fit_frequencies q a ->
  W (-Q) a ((2^+m*2)*M).
Proof.
move=> mp bound act; rewrite -[(-Q)]subr0.
apply: aer_fit_lattice_bound=> // k.
rewrite /aer_fit_weight expr0z mulr1.
have le : N (a k) <= 1*M.
  apply: (bound _ _ _ (act k))=> // x.
  by rewrite complex_modulus_mul aer_fit_character_modulus mulr1 mul1r.
by rewrite mul1r in le.
Qed.

Hypothesis lin : aer_fit_linear_action.

(** Source for [aer_fit_action_subtract]: blueprint eq:ce:inverse.
    Take differences of two admissible functions. *)
Lemma aer_fit_action_subtract f g a b :
  A f a -> A g b -> A (fun x => f x-g x) (a-b).
Proof.
move=> af ag; have [_ plus scale] := lin.
have eqn : (fun x => f x-g x) = (fun x => f x+(-1)*g x).
  by apply: funext=> x; rewrite mulN1r.
by rewrite eqn -[(-b)]mulN1r; apply: plus=> //; exact: scale.
Qed.

(** Source for [aer_fit_action_sum]: blueprint eq:ce:inverse.
    Finite sums commute with the action. *)
Lemma aer_fit_action_sum (I : Type) (D : seq I) (f : I -> X -> C) (a : I -> C) :
  (forall i, A (f i) (a i)) ->
  A (fun x => \sum_(i <- D) f i x) (\sum_(i <- D) a i).
Proof.
move=> act; have [zero plus _] := lin.
elim: D=> [|i D ih].
- have empty : (fun x => \sum_(i <- [::]) f i x) = (fun _ : X => (0:C))
    by apply: funext=> x; rewrite big_nil.
  by rewrite empty big_nil.
have cons : (fun x => \sum_(j <- i :: D) f j x) =
    (fun x => f i x+\sum_(j <- D) f j x)
  by apply: funext=> x; rewrite big_cons.
by rewrite cons big_cons; exact (plus _ _ _ _ (act i) ih).
Qed.

(** Source for [aer_fit_action_polynomial]: blueprint eq:ce:inverse.
    A trigonometric polynomial multiplier gives precisely the
    corresponding finite convolution of Fourier coefficients. *)
Lemma aer_fit_action_polynomial q a (b : coeff) (D : {fset L}) k :
  aer_fit_frequencies q a ->
  A (fun x => (\sum_(i <- D) b i*P i (h x))*(q x*P (-k) (h x)))
    (\sum_(i <- D) b i*a (k-i)).
Proof.
move=> act; have [_ _ scale] := lin.
pose f (i : L) (x : X) := b i*(q x*P (-(k-i)) (h x)).
have key i : A (f i) (b i*a (k-i)) := scale _ _ _ (act _).
have eqn : (fun x => (\sum_(i <- D) b i*P i (h x))*(q x*P (-k) (h x))) =
    (fun x => \sum_(i <- D) f i x).
  apply: funext=> x; rewrite mulr_suml; apply: eq_bigr=> i _.
  by rewrite /f opprB aer_fit_character_frequency; ring.
rewrite eqn; exact (aer_fit_action_sum _ key).
Qed.

(** Source for [aer_fit_action_multiply]: blueprint eq:ce:inverse.
    The partial sums of the multiplier converge uniformly.
    Testing the product consequently gives the convolution
    even when the measure has only a negative order bound. *)
Theorem aer_fit_action_multiply q a b M B k y :
  0 <= M -> aer_fit_control q M -> aer_fit_frequencies q a ->
  W Q b B -> A (fun x => V b (h x)*(q x*P (-k) (h x))) y ->
  mul b a k = y.
Proof.
move=> mp bound act wb val.
have wa := aer_fit_frequency_bound mp bound act.
have top : W `|-Q| b B by rewrite normrN ger0_norm.
apply: (aer_fit_sum_unique gn (aer_fit_multiply_sum k top wa)).
move=> e ep.
have divp : 0 < M+1 by lra.
have small : 0 < e/(M+1) by rewrite divr_gt0.
have finite := aer_fit_wiener_absolute (erefl true : 0 <= Q) wb.
have [D hit] := @aer_fit_synthesis_limit R _ E b P B
  (@aer_fit_character_modulus R m) finite _ small.
exists D=> D1 sub.
have poly := aer_fit_action_polynomial b D1 k act.
have diff := aer_fit_action_subtract val poly.
rewrite (real_seminorm_subtract gn.1 _ y).
apply: le_lt_trans (bound _ _ _ diff (ltW small) _) _.
  move=> x; rewrite -mulrBl !complex_modulus_mul aer_fit_character_modulus mulr1.
  exact (ler_wpM2r (complex_modulus_ge0 _) (ltW (hit D1 sub (h x)))).
rewrite -[e in _ < e](divfK (lt0r_neq0 divp)).
by rewrite ltr_pM2l // ltrDl.
Qed.
End FitAction.
