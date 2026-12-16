(** OpenAI (2026), Lemma 7.1. Bounding the rescaled slope on a smaller patch *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian FitIncrement FitDirectional FitEvaluation FitIdentity FitGradient
  FitGradientPower FitGradientInterior FitTangent.
From Federer Require Import EuclideanInnerProduct InnerNorm InnerNormInequalities EuclideanCoordinateMetric FiniteCoordinates.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitLocalTangent.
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
Local Notation cube := (@aer_fit_cube R m).
Local Notation Q := ((m+2)%:Z).
Variables (T : int) (a g : coeff) (A D0 : R) (y : E) (s r : R).
Hypotheses (tp : 1 <= T) (ac : W (T+1) a A) (gc : W (T+1) g D0)
  (sp : 0 < s) (inside : forall x, NO x < r ->
    emb s*V g x = V a (y+s *: x)-V a y).


(** Source for [aer_fit_local_tangent]: blueprint ce:fit.
    In the region where no cutoff is needed the rescaled
    slope is the slope of the original graph at the
    corresponding base point. *)
Lemma aer_fit_local_tangent i x :
  NO x < r -> V (d i g) x = V (d i a) (y+s *: x).
Proof.
move=> room.
have high : 2 <= T+1 by rewrite -[2]/(1+1:int) lerD2r.
have ac2 := aer_fit_wiener_order high (le_refl _) ac.
have gc2 := aer_fit_wiener_order high (le_refl _) gc.
have rp : 0 < r-NO x by rewrite subr_gt0.
apply: (@aer_fit_local_scale R m a g A D0 x (y+s *: x) s _ i ac2 gc2 sp rp).
move=> h hp hr.
have line : NO (x+h *: e i) < r.
  apply: le_lt_trans (inner_norm_triangle ip _ _) _.
  rewrite inner_normZ euclidean_coordinate_unit_norm mulr1 (ger0_norm (ltW hp)).
  by lra.
rewrite mulrBr (inside line) (inside room) scalerDr scalerA addrA.
by ring.
Qed.

Variable b : coeff.
Variables K B : R.
Hypotheses (bc : W (T+1) b K) (support : forall x, cube x -> V b x != 0 -> NO x < r)
  (scaled : forall i, exists v, W T v (B*A) /\
    forall x, cube x -> V v x = V b x*V (d i a) (y+s *: x)).

(** Source for [aer_fit_local_gradient]: blueprint ce:fit.
    The available rescaled expansion for a partial derivative
    gives the required coefficient bound for the localized
    gradient. *)
Lemma aer_fit_local_gradient i : W T (mul b (d i g)) (B*A).
Proof.
have pos := le_trans ler01 tp.
have down : T <= T+1 by rewrite lerDl ler01.
have b0 := aer_fit_wiener_order down (le_refl _) bc.
have dg := aer_fit_differentiation_bound i gc.
have [v [vc val]] := scaled i.
suff eqn : mul b (d i g) = v by rewrite eqn.
apply: (aer_fit_equal_coefficients pos (aer_fit_multiply_smooth pos b0 dg) vc)=> x cx.
rewrite (aer_fit_value_multiply x pos b0 dg) (val x cx).
case: (eqVneq (V b x) 0)=> [->|nz]; first by rewrite !mul0r.
by rewrite (@aer_fit_local_tangent i x (@support x cx nz)).
Qed.

(** Source for [aer_fit_local_quotient]: blueprint ce:fit.
    A uniform bound for the quotient and the preceding
    gradient bound give a strong estimate after restriction.
    No inverse power of the change of scale enters it. *)
Theorem aer_fit_local_quotient (j : nat) C0 :
  Q <= T -> -Q+j%:Z = T+1 -> 0 <= C0 ->
  (forall x, cube x -> N (V g x) <= C0*A) ->
  W (T+1) (iter j (mul b) g)
    ((@aer_fit_gradient_cost R m K ((2^+m*2)*C0) B j)*A).
Proof.
move=> low eqn cp cap.
have np : 0 <= T+1 by rewrite addr_ge0 ?ler01 //; exact (le_trans ler01 tp).
have start := aer_fit_sup_weak np gc (mulr_ge0 cp (aer_fit_wiener_nonnegative ac)) cap.
rewrite mulrA in start.
have bottom : `|-Q| <= T by rewrite normrN ger0_norm.
have high : -Q+j%:Z <= T+1 by rewrite eqn.
have result := @aer_fit_gradient_interior R m K ((2^+m*2)*C0) B
  T (-Q) g b D0 A bottom gc bc start aer_fit_local_gradient j high.
by rewrite eqn in result.
Qed.
End FitLocalTangent.
