(** OpenAI (2026), Lemma 7.1. Rescaling a smooth Fourier expansion *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian FitIncrement FitDirectional.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric FiniteCoordinates.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitTangent.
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
Local Notation e := (@coordinate_basis R m).


(** Source for [aer_fit_direction_scale]: blueprint ce:fit.
    Evaluate the linear part in a multiple of a coordinate
    direction. *)
Lemma aer_fit_direction_scale a x (s : R) i :
  dir a x (s *: e i) = emb s*V (d i a) x.
Proof.
have eqn := aer_fit_directional_linear a x s (e i) 0.
have zero : dir a x 0 = 0.
  rewrite /dir; apply: big1=> j _.
  by rewrite ffunE rmorph0 mul0r.
by rewrite addr0 zero addr0 aer_fit_directional_basis in eqn.
Qed.

(** Source for [aer_fit_value_lipschitz]: blueprint ce:fit.
    On an increment of length at most one the quadratic
    remainder can be included in the linear bound. *)
Lemma aer_fit_value_lipschitz a A x h :
  W 2 a A -> NO h <= 1 ->
  N (V a (x+h)-V a x) <= 5*NO h*A.
Proof.
move=> ac small.
have ac1 := @aer_fit_wiener_order R m 2 1 a A A (erefl true) (le_refl _) ac.
have da := @aer_fit_directional_bound R m 0 a A h ac1.
have bd : N (dir a x h) <= NO h*A.
  rewrite -(aer_fit_directional_value _ _ ac1).
  exact (aer_fit_function_bound x (le_refl _) da).
have rem := @aer_fit_remainder_bound R m a A x h ac.
have tri := real_seminorm_triangle gn.1 (V a (x+h)-V a x-dir a x h) (dir a x h).
rewrite subrK in tri.
apply: le_trans (le_trans tri (lerD rem bd)) _.
have scale : 5*NO h*A = 4*NO h*A+NO h*A by ring.
have low := ler_wpM2r (inner_norm_nonnegative ip h) small.
rewrite mul1r -expr2 in low.
have high := ler_wpM2r (aer_fit_wiener_nonnegative ac) (ler_wpM2l (ler0n R 4) low).
by rewrite scale; exact (lerD high (le_refl _)).
Qed.

(** Source for [aer_fit_linear_small]: blueprint ce:fit.
    A nonnegative number bounded by every sufficiently small
    positive multiple of a fixed constant is zero. *)
Lemma aer_fit_linear_small (y K r : R) :
  0 <= y -> 0 <= K -> 0 < r ->
  (forall h, 0 < h -> h < r -> y <= h*K) -> y = 0.
Proof.
move=> yp kp rp bound; apply/eqP; rewrite eq_le yp andbT.
rewrite leNgt; apply/negP=> pos.
have cp : 0 < K+1 by lra.
pose h := Num.min (r/2) (y/(K+1)).
have hp : 0 < h by rewrite /h lt_min divr_gt0 // divr_gt0.
have hr : h < r.
  have low : h <= r/2 by rewrite /h ge_min lexx.
  by lra.
have hy : h*(K+1) <= y by rewrite -ler_pdivlMr // /h ge_min lexx orbT.
have bad := bound h hp hr.
rewrite mulrDr mulr1 in hy; by lra.
Qed.

(** Source for [aer_fit_local_scale]: blueprint ce:fit.
    If the values agree on a neighbourhood after an affine
    rescaling, the coordinate derivatives agree at its centre.
    Compare the two quadratic remainders along that coordinate. *)
Theorem aer_fit_local_scale a b A B x y (s r : R) (i : 'I_m) :
  W 2 a A -> W 2 b B -> 0 < s -> 0 < r ->
  (forall h, 0 < h -> h < r ->
    emb s*(V b (x+h *: e i)-V b x) =
    V a (y+(s*h) *: e i)-V a y) ->
  V (d i b) x = V (d i a) y.
Proof.
move=> ac bc sp rp local.
pose Y := V (d i b) x-V (d i a) y.
have ap := aer_fit_wiener_nonnegative ac.
have bp := aer_fit_wiener_nonnegative bc.
have zp := ltW sp.
have kp : 0 <= 4*s*A+4*B by rewrite addr_ge0 ?mulr_ge0.
have vanish : N Y = 0.
  apply: (aer_fit_linear_small (complex_modulus_ge0 _) kp rp)=> h hp hr.
  have sh := mulr_gt0 sp hp.
  have one := @aer_fit_remainder_bound R m a A y ((s*h) *: e i) ac.
  have two := @aer_fit_remainder_bound R m b B x (h *: e i) bc.
  rewrite aer_fit_direction_scale inner_normZ euclidean_coordinate_unit_norm
    mulr1 (ger0_norm (ltW sh)) in one.
  rewrite aer_fit_direction_scale inner_normZ euclidean_coordinate_unit_norm
    mulr1 (ger0_norm (ltW hp)) in two.
  pose X := V b (x+h *: e i)-V b x-emb h*V (d i b) x.
  pose Z := V a (y+(s*h) *: e i)-V a y-emb (s*h)*V (d i a) y.
  have same : Z-emb s*X = emb (s*h)*Y.
    rewrite /Z /X /Y -(local h hp hr) rmorphM; ring.
  have tri := real_seminorm_triangle gn.1 Z (-(emb s*X)).
  rewrite same (real_seminorm_negate gn.1) !complex_modulus_mul !complex_modulus_real
    (ger0_norm (ltW sh)) (ger0_norm zp) in tri.
  rewrite -(ler_pM2l sh).
  apply: le_trans (le_trans tri (lerD one (ler_wpM2l zp two))) _.
  have eqn : 4*(s*h)^+2*A+s*(4*h^+2*B) = s*h*(h*(4*s*A+4*B)) by ring.
  by rewrite eqn.
case: (eqVneq Y 0)=> [eqn|ne]; last by have := complex_modulus_gt0 ne; rewrite vanish ltxx.
apply/eqP; rewrite -subr_eq0; exact/eqP/eqn.
Qed.
End FitTangent.
