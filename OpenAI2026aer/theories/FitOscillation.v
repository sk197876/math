(** OpenAI (2026), Lemma 7.1. Oscillation along a base segment *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian FitIncrement FitDirectional.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric FiniteCoordinates.
From Federer Require Import GrassmannAbbreviations ComplexModulusFiniteSum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitOscillation.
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
Variables (a : coeff) (A e0 : R).
Hypotheses (ac : W 2 a A) (ep : 0 < e0).
Local Notation M := (m%:R:R).


(** Source for [aer_fit_linear_oscillation]: blueprint ce:fit.
    Bound the linear part by summing the coordinate estimates. *)
Lemma aer_fit_linear_oscillation x h :
  (forall i, N (V (d i a) x) <= e0) ->
  N (dir a x h) <= M*(NO h*e0).
Proof.
move=> each.
apply: le_trans (complex_modulus_finite_sum _) _.
have eqn0 (I : finType) : #|I|%:R*(NO h*e0) = \sum_(j : I) (NO h*e0)
  by rewrite sumr_const mulr_natl.
have eqn := eqn0 [the finType of 'I_m].
rewrite card_ord in eqn; rewrite eqn.
apply: ler_sum=> i _; rewrite complex_modulus_mul complex_modulus_real.
apply: le_trans (ler_wpM2l (normr_ge0 _) (each i)) _.
exact (ler_wpM2r (ltW ep) (@euclidean_coordinate_norm_bound R m i h)).
Qed.

(** Source for [aer_fit_oscillation_step]: blueprint ce:fit.
    On a short increment the quadratic remainder is bounded
    by the same tolerance times the step length. *)
Lemma aer_fit_oscillation_step x h :
  (forall i, N (V (d i a) x) <= e0) -> 4*A*NO h <= e0 ->
  N (V a (x+h)-V a x) <= (M+1)*e0*NO h.
Proof.
move=> each short.
have rem := @aer_fit_remainder_bound R m a A x h ac.
have tri := real_seminorm_triangle gn.1 (V a (x+h)-V a x-dir a x h) (dir a x h).
rewrite subrK in tri.
apply: le_trans (le_trans tri (lerD rem (aer_fit_linear_oscillation h each))) _.
have eqn : (M+1)*e0*NO h = e0*NO h+M*(NO h*e0) by ring.
have first : 4*NO h^+2*A = 4*A*NO h*NO h by ring.
rewrite eqn first lerD2r.
exact (ler_wpM2r (inner_norm_nonnegative _ _) short).
Qed.

(** Source for [aer_fit_oscillation]: blueprint ce:fit.
    Divide the segment into equal pieces. The number of
    pieces may depend on the second derivative bound, whereas
    the oscillation estimate is independent of that bound. *)
Theorem aer_fit_oscillation x :
  NO x <= 1 ->
  (forall y, NO y <= NO x -> forall i, N (V (d i a) y) <= e0) ->
  N (V a x-V a 0) <= (M+1)*e0.
Proof.
move=> size small.
have high : 0 <= 4*A by rewrite mulr_ge0 ?ler0n ?(aer_fit_wiener_nonnegative ac).
pose n := Num.Def.archi_bound (4*A/e0).
have le : 4*A/e0 < n%:R := archi_boundP (divr_ge0 high (ltW ep)).
have np := le_lt_trans (divr_ge0 high (ltW ep)) le.
have ne := lt0r_neq0 np.
have ih : 0 <= (n%:R:R)^-1 by rewrite invr_ge0 ltW.
pose h := (n%:R:R)^-1 *: x.
have len : NO h <= (n%:R:R)^-1.
  have bnd := ler_wpM2l ih size.
  by rewrite mulr1 in bnd; rewrite /h inner_normZ (ger0_norm ih).
have short : 4*A*NO h <= e0.
  apply: le_trans (ler_wpM2l high len) _.
  rewrite ler_pdivrMr //.
  by move: (ltW le); rewrite ler_pdivrMr // [e0*_]mulrC.
have cp : 0 <= (M+1)*e0 by rewrite mulr_ge0 ?addr_ge0 ?ler0n ?ltW.
pose z (i : nat) := (i%:R:R) *: h.
have bound i : (i <= n)%N ->
    N (V a (z i)-V a 0) <= i%:R*((M+1)*e0*NO h).
  elim: i=> [|i prev] low.
  - by rewrite /z scale0r subrr (real_seminorm_zero gn.1) mul0r.
  have room : NO (z i) <= NO x.
    rewrite /z /h scalerA inner_normZ.
    have hi : 0 <= i%:R/(n%:R:R) by rewrite divr_ge0 ?ler0n.
    rewrite (ger0_norm hi) -[leRHS]mul1r.
    apply: (ler_wpM2r (inner_norm_nonnegative ip x)).
    by rewrite ler_pdivrMr // mul1r ler_nat; exact (ltnW low).
  have step := aer_fit_oscillation_step (small _ room) short.
  have tri := real_seminorm_triangle gn.1
    (V a (z i+h)-V a (z i)) (V a (z i)-V a 0).
  rewrite addrA subrK in tri.
  have next : z i.+1 = z i+h by rewrite /z -addn1 natrD scalerDl scale1r.
  rewrite next -[i.+1]add1n natrD mulrDl mul1r.
  exact (le_trans tri (lerD step (prev (ltnW low)))).
have final := bound n (leqnn _).
have last : z n = x by rewrite /z /h scalerA mulfV // scale1r.
rewrite last mulrCA in final.
apply: le_trans final _; rewrite -[leRHS]mulr1.
apply: (ler_wpM2l cp).
rewrite -[1 in leRHS](mulfV ne); exact (ler_wpM2l (ltW np) len).
Qed.
End FitOscillation.
