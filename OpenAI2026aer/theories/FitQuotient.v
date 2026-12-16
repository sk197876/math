(** OpenAI (2026), Lemma 7.1. A uniform norm for the rescaled graph *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitResolvent FitBox FitMonomial FitDilation
  FitEvaluation FitTransform FitRescale FitLaplacian FitIncrement FitDirectional FitTangent
  FitGradientPower FitGradientInterior FitLocalTangent FitMagnification.
From Federer Require Import GrassmannAbbreviations CircularTrigonometryUP CircularTrigonometrySealed
  EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitQuotient.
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
Variables (u : E -> C) (K p : R).
Hypotheses (kp : 0 <= K) (pr : p < r)
  (smallcut : forall z : E, (forall i, `|z i| <= 1) -> exists a,
      W D a K /\ forall x, cube x -> V a x = u x*wave z x)
  (plateau : forall x, NO x <= p -> u x = 1)
  (support : forall x, u x != 0 -> NO x < r).
Local Notation steps := ((m+2+n.+1)%N).
Local Notation cost := (@aer_fit_gradient_cost R m K ((2^+m*2)*5) K steps).


(** Source for [aer_fit_scaled_gradient]: blueprint ce:fit.
    Only the original order of the gradient is used to
    construct its rescaling. *)
Lemma aer_fit_scaled_gradient (a : coeff) A y (s : R) i :
  W D a A -> 0 < s -> s <= 1 ->
  exists h, W T h (K*A) /\
    forall x, cube x -> V h x = u x*V (d i a) (y+s *: x).
Proof.
move=> ac sp small.
have high1 : D = T+1 by rewrite addrC.
have base : T <= D by rewrite high1 lerDl ler01.
have low z (hit : forall i, `|(z : E) i| <= 1) :
    exists b, W T b K /\ forall x, cube x -> V b x = u x*wave z x.
  have [b [bc agree]] := @smallcut _ hit.
  exists b; split=> //; exact (aer_fit_wiener_order base (le_refl _) bc).
have der : W T (d i a) A.
  apply: aer_fit_differentiation_bound; by rewrite -high1.
have norm : `|s| <= 1 by rewrite ger0_norm ?(ltW sp).
rewrite [K*A]mulrC.
exact (@aer_fit_rescale R m n u K kp low (d i a) A y s der norm).
Qed.

(** Source for [aer_fit_quotient]: blueprint ce:fit.
    A single constant controls all smaller scales. On the
    inner ball the expansion represents the exact increment
    quotient of the original graph. *)
Theorem aer_fit_quotient (a : coeff) A y (s : R) :
  W D a A -> 0 < s -> s <= 1 ->
  exists f, W D f (cost*A) /\
    forall x, NO x <= p -> emb s*V f x = V a (y+s *: x)-V a y.
Proof.
move=> ac sp small.
have [g [D0 [gc cap val]]] := @aer_fit_magnification R m n v M r high mp room
  cut bound inner outer a A y s ac sp small.
have [b [bc fixed]] := @aer_fit_cutoff_coefficients R m n.+1 u K smallcut.
have bp x (cx : cube x) : V b x != 0 -> NO x < r.
  by rewrite (fixed x cx); exact (@support x).
have grad i : exists h, W T h (K*A) /\
    forall x, cube x -> V h x = V b x*V (d i a) (y+s *: x).
  have [h [hc loc]] := aer_fit_scaled_gradient y i ac sp small.
  exists h; split=> // x cx; by rewrite (fixed x cx) (loc x cx).
have one : (1:int) <= T.
  apply: le_trans _ high; change (1 <= m+2)%N; by rewrite addn2.
have hi : D = T+1 by rewrite addrC.
have eqn : -Q+steps%:Z = T+1 by rewrite (PoszD (m+2) n.+1) addKr hi.
have ac1 : W (T+1) a A by rewrite -hi.
have gc1 : W (T+1) g D0 by rewrite -hi.
have bc1 : W (T+1) b K by rewrite -hi.
have paid := @aer_fit_local_quotient R m T a g A D0 y s r one ac1 gc1 sp val
  b K K bc1 bp grad steps 5 high eqn (ler0n _ _) cap.
exists (iter steps (mul b) g); split; first by rewrite hi.
move=> x px.
have rx := le_lt_trans px pr.
have cx : cube x.
  move=> i; exact (le_lt_trans (@euclidean_coordinate_norm_bound R m i x)
    (lt_le_trans rx room)).
have tp : (0:int) <= D by [].
have same j : V (iter j (mul b) g) x = V g x.
  elim: j=> [//|j ih].
  rewrite iterS (aer_fit_value_multiply x tp bc (aer_fit_cut_smooth j tp bc gc)).
  by rewrite (fixed x cx) (@plateau x px) mul1r.
by rewrite same; exact (val x rx).
Qed.
End FitQuotient.
