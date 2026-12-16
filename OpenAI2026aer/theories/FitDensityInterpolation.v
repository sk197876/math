(** OpenAI (2026), Lemma 7.1. Smallness of the local density fluctuation *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitPhase FitPhaseRemainder FitLaplacian FitIncrement FitDirectional FitEvaluation FitResolvent FitMonomial FitInterpolation
  FitOscillation FitGradient.
From Federer Require Import EuclideanInnerProduct InnerNorm EuclideanCoordinateMetric FiniteCoordinates.
From Federer Require Import GrassmannAbbreviations ComplexModulusFiniteSum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitDensityInterpolation.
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
Local Notation cst := (@aer_fit_constant R m).
Local Notation cube := (@aer_fit_cube R m).
Local Notation Q := ((m+2)%:Z).
Local Notation M := (m%:R:R).
Local Notation sub a b := (fun k => a k-b k).
Variables (s T : int) (A B eps : R).
Hypotheses (sp : s <= 0) (tp : 1 <= T) (ap : 0 <= A) (bp : 0 < B) (ep : 0 < eps).


(** Source for [aer_fit_density_interpolation]: blueprint ce:fit.
    Interpolate first on the gradient. Small oscillation of
    the density follows on a smaller patch. Multiplication by
    a second cut-off permits interpolation of the density
    itself up to one order below the given bound. *)
Theorem aer_fit_density_interpolation :
  exists delta, 0 < delta /\ forall a v w (r : R),
    W (T+1) a A -> W (T+1) v B -> W (T+1) w B ->
    r <= 1 ->
    (forall x, cube x -> V v x != 0 -> NO x <= r) ->
    (forall x, NO x <= r -> V w x = 1) ->
    (forall i, W s (mul w (d i a)) delta) ->
    W T (mul v (sub a (cst (V a 0)))) eps.
Proof.
have pos := le_trans ler01 tp.
have hi : -Q <= T by apply: le_trans _ pos; rewrite oppr_le0.
have bp0 := ltW bp.
have mb := mulr_ge0 bp0 (addr_ge0 ap ap).
have [d0 [dp second]] := @aer_fit_interpolation_small R m (-Q) T _ _ hi mb ep.
pose price := (2^+m*2)*(B*(M+1)).
have kp : 0 < price.
  have two : (0:R) < 2 by [].
  have high : 0 < M+1 by have := ler0n R m; lra.
  exact (mulr_gt0 (mulr_gt0 (exprn_gt0 m two) two) (mulr_gt0 bp high)).
pose e1 := d0/price.
have epos : 0 < e1 by rewrite /e1 divr_gt0.
have [delta [small first]] := @aer_fit_interpolation_small R m s 0 _ _
  sp (mulr_ge0 bp0 ap) epos.
exists delta; split=> // a v w r ac vc wc rp support plateau minor.
have low : 1 <= T+1 by rewrite -[1 in leLHS]add0r lerD2r.
have tp1 := le_trans ler01 low.
have two : 2 <= T+1 by rewrite -[2]/(1+1:int) lerD2r.
have ac2 := aer_fit_wiener_order two (le_refl _) ac.
have wc1 := aer_fit_wiener_order low (le_refl _) wc.
have max := aer_fit_function_bound 0 tp1 ac.
have cc := aer_fit_wiener_order (le_refl _) max
  (@aer_fit_constant_bound R m (V a 0) (T+1)).
have diff := aer_fit_wiener_subtract ac cc.
have global := aer_fit_multiply_smooth tp1 vc diff.
have on x (hit : NO x <= r) i : N (V (d i a) x) <= e1.
  have da := aer_fit_wiener_order tp (le_refl _) (aer_fit_differentiation_bound i ac).
  have high := aer_fit_multiply_smooth ler01 wc1 da.
  have cut := first _ (minor i) high.
  have bound := aer_fit_function_bound x (le_refl _) cut.
  by rewrite (aer_fit_value_multiply x ler01 wc1 da) (plateau x hit) mul1r in bound.
have cap x (cx : cube x) :
    N (V (mul v (sub a (cst (V a 0)))) x) <= B*((M+1)*e1).
  rewrite (aer_fit_value_multiply x tp1 vc diff) (aer_fit_value_subtract x tp1 ac cc)
    aer_fit_value_constant complex_modulus_mul.
  case: (eqVneq (V v x) 0)=> [eqn|nz].
  - rewrite eqn (real_seminorm_zero gn.1) mul0r.
    by apply: mulr_ge0 bp0 _; rewrite mulr_ge0 ?addr_ge0 ?ler0n ?(ltW epos).
  have hit := support _ cx nz.
  apply: le_trans (ler_wpM2r (complex_modulus_ge0 _)
    (aer_fit_function_bound x tp1 vc)) _.
  apply: (ler_wpM2l bp0).
  apply: (@aer_fit_oscillation R m a A e1 ac2 epos x (le_trans hit rp)).
  move=> y le; exact (on y (le_trans le hit)).
have plus : 0 <= B*((M+1)*e1) by apply: mulr_ge0 bp0 _; rewrite mulr_ge0 ?addr_ge0 ?ler0n ?(ltW epos).
have weak := aer_fit_sup_weak tp1 global plus cap.
have eqn : (2^+m*2)*(B*((M+1)*e1)) = d0.
  have bnd : e1*price = d0 by rewrite /e1 divfK ?lt0r_neq0.
  by rewrite -[RHS]bnd /price; ring.
rewrite eqn in weak; exact (second _ weak global).
Qed.
End FitDensityInterpolation.
