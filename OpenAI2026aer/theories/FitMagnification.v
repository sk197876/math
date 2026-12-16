(** OpenAI (2026), Lemma 7.1. A quotient at an arbitrary fitting scale *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitResolvent FitBox FitMonomial FitDilation
  FitEvaluation FitTransform FitRescale FitLaplacian FitIncrement FitDirectional FitTangent
  FitGradientPower FitGradientInterior FitLocalTangent.
From Federer Require Import GrassmannAbbreviations CircularTrigonometryUP CircularTrigonometrySealed
  EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMagnification.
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
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation NO := (inner_norm ip).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation Q := ((m+2)%:Z).
Variable n : nat.
Local Notation T := (n%:Z).
Local Notation D := (n.+1%:Z).
Variables (v : E -> C) (M r : R).
Hypotheses (high : Q <= T) (mp : 0 <= M) (room : r <= pi)
  (cut : forall z : E, (forall i, `|z i| <= 1) -> exists a,
      W D a M /\ forall x, cube x -> V a x = v x*wave z x)
  (bound : forall x, N (v x) <= 1)
  (inner : forall x, NO x < r -> v x = 1)
  (outer : forall x, v x != 0 -> NO x <= 1).


(** Source for [aer_fit_magnification]: blueprint ce:fit.
    Subtract the value at the new centre and divide by the
    scale. The full norm obtained by direct rescaling may be
    large. The values nevertheless have a uniform bound. *)
Theorem aer_fit_magnification (a : coeff) A y (s : R) :
  W D a A -> 0 < s -> s <= 1 ->
  exists g D0, [ /\ W D g D0,
    (forall x, cube x -> N (V g x) <= 5*A) &
    forall x, NO x < r -> emb s*V g x = V a (y+s *: x)-V a y ].
Proof.
move=> ac sp small.
have pos := ltW sp.
have norm : `|s| <= 1 by rewrite ger0_norm.
have tp : (0:int) <= D by [].
have high1 : (1:int) <= T.
  apply: le_trans _ high; change (1 <= m+2)%N; by rewrite addn2.
have two : (2:int) <= D.
  have eqn : D = T+1 by rewrite addrC.
  by rewrite eqn -[2]/(1+1:int) lerD2r.
have ac2 := aer_fit_wiener_order two (le_refl _) ac.
have [b [bc hit]] := @aer_fit_rescale R m n.+1 v M mp cut a A y s ac norm.
have [c [cc fixed]] := @aer_fit_cutoff_coefficients R m n.+1 v M cut.
pose f k := b k-V a y*c k.
have fc : W D f (A*M+N (V a y)*M)
  := aer_fit_wiener_subtract bc (aer_fit_wiener_scale _ cc).
pose g k := emb (s^-1)*f k.
have gc := aer_fit_wiener_scale (emb (s^-1)) fc.
have sn := lt0r_neq0 sp.
have val x (cx : cube x) :
    emb s*V g x = v x*(V a (y+s *: x)-V a y).
  rewrite /g (aer_fit_value_scale _ _ tp fc) mulrA -rmorphM mulfV // rmorph1 mul1r.
  rewrite /f (aer_fit_value_subtract x tp bc (aer_fit_wiener_scale _ cc)).
  by rewrite (aer_fit_value_scale _ _ tp cc) (hit x cx) (fixed x cx); ring.
exists g, (N (emb (s^-1))*(A*M+N (V a y)*M)); split=> // x.
- move=> cx; have eqn := congr1 N (val x cx).
  rewrite !complex_modulus_mul complex_modulus_real (ger0_norm pos) in eqn.
  rewrite -(ler_pM2l sp) eqn.
  case: (eqVneq (v x) 0)=> [eq0|nz].
  + rewrite eq0 (real_seminorm_zero gn.1) mul0r.
    by rewrite !mulr_ge0 ?(aer_fit_wiener_nonnegative ac) ?ler0n.
  have len : NO (s *: x) <= s.
    have le := ler_wpM2l pos (@outer x nz).
    by rewrite mulr1 in le; rewrite inner_normZ (ger0_norm pos).
  have le := @aer_fit_value_lipschitz R m a A y (s *: x) ac2 (le_trans len small).
  apply: le_trans (ler_wpM2r (complex_modulus_ge0 _) (bound x)) _.
  rewrite mul1r; apply: le_trans le _.
  rewrite [s*(5*A)]mulrCA mulrA.
  exact (ler_wpM2r (aer_fit_wiener_nonnegative ac) (ler_wpM2l (ler0n _ _) len)).
move=> rx.
have cx : cube x.
  move=> i; exact (le_lt_trans (@euclidean_coordinate_norm_bound R m i x)
    (lt_le_trans rx room)).
by rewrite (val x cx) (@inner x rx) mul1r.
Qed.
End FitMagnification.
