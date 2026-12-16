(** OpenAI (2026), Lemma 7.1. Complex exponentials on the circle *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From Federer Require Import RealTrigonometryUP CircularTrigonometryUP
  CircularTrigonometrySealed ComplexScalarCoordinateBounds.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPhase.
Variable R : realType.
Local Notation C := (ComplexScalars.C R).
Local Notation emb := (ComplexScalars.embed R).
Local Notation ii := (ComplexScalars.ii R).
Local Notation N := (@complex_modulus R).
Local Notation re := (@ComplexScalars.re R).
Local Notation im := (@ComplexScalars.im R).
Local Notation law := (ComplexScalars.laws R).
Local Notation S := (@CircularTrigonometry.sine R).
Local Notation K := (@CircularTrigonometry.cosine R).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation trig := (@CircularTrigonometry.laws R).
Local Notation basic := (circular_trig_basic trig).


(** Source for [aer_fit_complex]: blueprint eq:ce:inverse.
    Write the scalar operations of the Fourier series in real
    and imaginary coordinates. *)
Definition aer_fit_complex (x y : R) := emb x+ii*emb y.
Local Notation c := aer_fit_complex.

(** Source for [aer_fit_complex_real]: blueprint eq:ce:inverse.
    The first coordinate is the real part. *)
Lemma aer_fit_complex_real x y : re (c x y) = x.
Proof. by rewrite /c (complex_re_add law) re_embed re_i_real addr0. Qed.

(** Source for [aer_fit_complex_imaginary]: blueprint eq:ce:inverse.
    The second coordinate is the imaginary part. *)
Lemma aer_fit_complex_imaginary x y : im (c x y) = y.
Proof. by rewrite /c (complex_im_add law) im_embed im_i_real add0r. Qed.

(** Source for [aer_fit_complex_modulus]: blueprint eq:ce:inverse.
    Compute the modulus from the coordinates. *)
Lemma aer_fit_complex_modulus x y : N (c x y)^+2 = x^+2+y^+2.
Proof.
by rewrite complex_modulus_sqr /norm_square aer_fit_complex_real aer_fit_complex_imaginary.
Qed.

(** Source for [aer_fit_complex_bound]: blueprint eq:ce:inverse.
    Coordinate bounds give a bound for the complex integral. *)
Lemma aer_fit_complex_bound x y : N (c x y) <= `|x|+ `|y|.
Proof.
rewrite -(ler_sqr (complex_modulus_ge0 _) (addr_ge0 (normr_ge0 _) (normr_ge0 _)))
  aer_fit_complex_modulus sqrrD -!normrX (ger0_norm (sqr_ge0 x)) (ger0_norm (sqr_ge0 y)).
rewrite lerD2r lerDl.
by rewrite mulr2n addr_ge0 // mulr_ge0 ?normr_ge0.
Qed.

(** Source for [aer_fit_imaginary_modulus]: blueprint
    eq:ce:inverse. The imaginary unit has modulus one. *)
Lemma aer_fit_imaginary_modulus : N ii = 1.
Proof.
have pos := complex_modulus_ge0 ii.
have sq : N ii ^+ 2 = 1^+2.
  by rewrite complex_modulus_sqr /norm_square (complex_re_i law) (complex_im_i law)
    expr0n /= add0r.
by apply/eqP; rewrite eq_le -(ler_sqr pos ler01) -(ler_sqr ler01 pos) sq !lexx.
Qed.

(** Source for [aer_fit_phase]: blueprint eq:ce:inverse.
    Use the circle of length twice the half-period. *)
Definition aer_fit_phase (x : R) := c (K x) (S x).
Local Notation P := aer_fit_phase.

(** Source for [aer_fit_phase_zero]: blueprint eq:ce:inverse.
    The zero frequency contributes a constant. *)
Lemma aer_fit_phase_zero : P 0 = 1.
Proof.
by rewrite /P /c (real_cosine_zero basic) (real_sine_zero basic)
  rmorph1 rmorph0 mulr0 addr0.
Qed.

(** Source for [aer_fit_phase_add]: blueprint eq:ce:inverse.
    Products add the phases. *)
Lemma aer_fit_phase_add x y : P (x+y) = P x*P y.
Proof.
apply: coordinates_injective.
- by rewrite re_mul /P !aer_fit_complex_real !aer_fit_complex_imaginary
    (circular_trig_cosine_add trig).
by rewrite im_mul /P !aer_fit_complex_real !aer_fit_complex_imaginary
  (circular_trig_sine_add trig) addrC.
Qed.

(** Source for [aer_fit_phase_opposite]: blueprint eq:ce:inverse.
    Negating the phase gives the complex conjugate. *)
Lemma aer_fit_phase_opposite x : P (-x) = conjugate (P x).
Proof.
by rewrite /P /conjugate aer_fit_complex_real aer_fit_complex_imaginary
  (circular_trig_cosine_even trig) (real_sine_odd basic) /c rmorphN mulrN.
Qed.

(** Source for [aer_fit_phase_modulus]: blueprint eq:ce:inverse.
    All Fourier modes have modulus one. *)
Lemma aer_fit_phase_modulus x : N (P x) = 1.
Proof.
have pos := complex_modulus_ge0 (P x).
have sq : N (P x)^+2 = 1^+2.
  by rewrite /P aer_fit_complex_modulus (circular_trig_unit trig) expr1n.
by apply/eqP; rewrite eq_le -(ler_sqr pos ler01) -(ler_sqr ler01 pos) sq !lexx.
Qed.

(** Source for [aer_fit_phase_period]: blueprint eq:ce:inverse.
    Integer frequencies give periodic functions. *)
Lemma aer_fit_phase_period (k : int) : P (k%:~R*(pi+pi)) = 1.
Proof.
have first : P (pi+pi) = 1.
  by rewrite /P /c (real_cosine_half_period basic) (real_sine_half_period basic)
    (circular_trig_sine_pi trig) (circular_trig_cosine_pi trig)
    oppr0 opprK rmorph1 rmorph0 mulr0 addr0.
have pos (n : nat) : P (n%:R*(pi+pi)) = 1.
  elim: n=> [|n ih]; first by rewrite mul0r aer_fit_phase_zero.
  by rewrite -addn1 natrD mulrDl mul1r aer_fit_phase_add ih first mul1r.
case: (intP k)=> [|n|n]; first exact (pos 0%N).
- exact (pos n.+1).
rewrite intrN mulNr aer_fit_phase_opposite.
change (conjugate (P (n.+1%:R*(pi+pi))) = 1).
by rewrite pos -[1](@rmorph1 _ _ emb) conjugate_real.
Qed.

(** Source for [aer_fit_phase_separation]: blueprint eq:ce:inverse.
    The denominator of the finite geometric sum is separated
    from zero away from the origin of the principal interval. *)
Lemma aer_fit_phase_separation x d :
  0 <= d -> d <= `|x| -> `|x| <= pi -> 1-K d <= N (1-P x).
Proof.
move=> dp low high.
have le : K `|x| <= K d.
  case: (eqVneq d `|x|)=> [->|ne]; first exact: le_refl.
  have lt : d < `|x| by rewrite lt_neqAle ne low.
  exact (ltW (circular_trig_cosine_decreases trig dp (le_trans low high)
    (normr_ge0 _) high lt)).
have eqn : K `|x| = K x.
  case: (lerP 0 x)=> s; first by rewrite ger0_norm.
  by rewrite ler0_norm ?ltW // (circular_trig_cosine_even trig).
rewrite eqn in le.
have re0 := complex_modulus_real_part_bound (1-P x).
rewrite (complex_re_add law) (complex_re_one law) re_neg /P aer_fit_complex_real in re0.
exact (le_trans (lerB (le_refl _) le) (le_trans (ler_norm _) re0)).
Qed.
End FitPhase.
