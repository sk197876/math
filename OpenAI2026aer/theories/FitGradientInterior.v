(** OpenAI (2026), Lemma 7.1. Gradient estimates on a smaller patch *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitAssociative FitLeibniz FitCommuting
  FitGradient FitGradientPower.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitGradientInterior.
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
Local Notation d := (@aer_fit_differentiate R m).
Local Notation idx := (option 'I_m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation cut z n a := (iter n (mul z) a).
Variables (K A B : R).
Local Notation M := (m%:R:R).


(** Source for [aer_fit_gradient_cost]: blueprint ce:fit.
    Start with the bound in a negative order. A derivative
    on a cut-off costs the preceding bound, whereas a
    derivative on the function uses the given gradient
    estimate. *)
Fixpoint aer_fit_gradient_cost (j : nat) : R :=
  match j with
  | O => A
  | S n =>
    let C0 := K*aer_fit_gradient_cost n in
    C0+M*(n.+1%:R*C0+K^+n*B)
  end.
Local Notation cost := aer_fit_gradient_cost.

Variables (T s : int) (a b : coeff) (A0 U : R).
Hypotheses (bottom : `|s| <= T) (ac : W (T+1) a A0) (bc : W (T+1) b K)
  (start : W s a (A*U)) (grad : forall i, W T (mul b (d i a)) (B*U)).
Local Notation level n := (s+n%:Z).

(** Source for [aer_fit_gradient_interior]: blueprint ce:fit.
    The strong norm of the original function need not be
    bounded uniformly. After inserting powers of a single
    cut-off only the weak norm and the local gradient
    bound enter the estimate. *)
Theorem aer_fit_gradient_interior j :
  level j <= T+1 -> W (level j) (cut b j a) (cost j*U).
Proof.
have tp := le_trans (normr_ge0 _) bottom.
have down : T <= T+1 by rewrite lerDl ler01.
have b0 := aer_fit_wiener_order down (le_refl _) bc.
elim: j=> [|n ih] top; first by rewrite addr0.
have next : level n.+1 = level n+1 by rewrite -addrA [n%:Z+1]addrC.
rewrite next lerD2r in top.
have low : `|level n| <= T.
  rewrite ler_norml top andbT.
  move: bottom; rewrite ler_norml=> /andP[lo _].
  apply: le_trans lo _; by rewrite lerDl.
have prior := ih (le_trans top down).
have b1 := aer_fit_wiener_order low (le_refl _) b0.
have here := aer_fit_multiply_bound b1 prior.
have each i : W (level n) (d i (cut b n.+1 a))
    (n.+1%:R*(K*(cost n*U))+K^+n*(B*U)).
  have db := aer_fit_wiener_order low (le_refl _) (aer_fit_differentiation_bound i bc).
  have first := aer_fit_wiener_scale (n.+1%:R:C) (aer_fit_multiply_bound db prior).
  have eqn : N (n.+1%:R:C) = n.+1%:R.
    by rewrite -[n.+1%:R](@rmorph_nat _ _ emb) complex_modulus_real ger0_norm ?ler0n.
  rewrite eqn in first.
  have last := aer_fit_wiener_order top (le_refl _) (grad i).
  rewrite (@aer_fit_cut_derivative R m T a b A0 K tp ac bc n i) [cut b n.+1 (d i a)]iterSr.
  exact (aer_fit_wiener_add first (aer_fit_cut_order n b1 last)).
have total := aer_fit_gradient here each.
have eqn : cost n.+1*U = K*(cost n*U)+M*(n.+1%:R*(K*(cost n*U))+K^+n*(B*U)).
  change ((K*cost n+M*(n.+1%:R*(K*cost n)+K^+n*B))*U =
    K*(cost n*U)+M*(n.+1%:R*(K*(cost n*U))+K^+n*(B*U))).
  by ring.
by rewrite next eqn.
Qed.
End FitGradientInterior.
