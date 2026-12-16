(** OpenAI (2026), Lemma 7.1. An exact solution of the linearised equation on an inner patch *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitResolvent FitMonomial FitValueSum FitMatrix FitLaplacian FitIteration FitSecondOrder
  FitGraphJets FitEllipticMap FitGraphOperator FitMetric FitDrift
  FitGramFormula FitSecantFormula FitGraphTrace FitGraphSecant FitIdentity FitDriftFormula FitJacobiProduct.
From Federer Require Import GrassmannAbbreviations.
From OpenAI2026aer Require Import FitGraphFlux FitJacobi FitMomentOperator FitDensityRule
  FitRepair FitPairResidual.
From OpenAI2026aer Require Import FitRows FitBootstrap FitImprove FitHomogeneous.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitLinearImprove.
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
Local Notation cst := (@aer_fit_constant R m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation matrix p q := ('I_p -> 'I_q -> coeff).
Local Notation plus a b := (fun i j k => a i j k+b i j k).
Local Notation sub a b := (fun i j k => a i j k-b i j k).
Local Notation tr a := (fun i j => a j i).
Local Notation MB := (@aer_fit_matrix_bound R m).
Local Notation ev := (@aer_fit_matrix_value R m).
Local Notation mm := (@aer_fit_matrix_product R m).
Local Notation Id := (@aer_fit_matrix_unit R m).
Variables (l : nat) (t : int).
Local Notation slope := ('I_l -> 'I_m -> coeff).
Local Notation base := ('I_m -> 'I_m -> coeff).
Local Notation gram A := (1%:M+A^T *m A).
Local Notation unit := (1%:M : 'M[C]_m).
Local Notation field := ('I_l -> coeff).
Local Notation d := (@aer_fit_differentiate R m).
Local Notation S := (@aer_fit_system R m 'I_l).
Local Notation diff a b := (fun j k => a j k-b j k).
Local Notation A := (@aer_fit_slope R m l).
Local Notation D := (@aer_fit_hessian R m l).
Local Notation labels := ([the finType of (('I_m * 'I_m)+('I_m * 'I_l))%type]).
Local Notation idx := (option 'I_m).
Local Notation part := (@aer_fit_partial R m).
Local Notation lap := (@aer_fit_laplacian R m).
Local Notation Zero := (fun (_ : 'I_l) (_ : L) => (0:C)).
Local Notation source := (@aer_fit_graph_source m l).
Local Notation first := (@aer_fit_graph_first m l).
Local Notation second := (@aer_fit_graph_second m l).
Local Notation row f j r := (part (first j r) (part (second j r) (f (source j r)))).
Local Notation coeffs := (@aer_fit_graph_coefficient R m l).
Local Notation equation := (@aer_fit_graph_operator R m l).
Local Notation measureG := (@aer_fit_metric R m l t).
Local Notation drift := (@aer_fit_drift_series R m l).
Local Notation M := (m%:R:R).
Local Notation L0 := (l%:R:R).
Local Notation B := (@aer_fit_graph_drift R m l).
Local Notation K := (@aer_fit_secant_size R m l).
Local Notation K1 := (@aer_fit_secant_stability R m l).
Local Notation coeff0 := (@aer_fit_secant R m l).
Local Notation S0 c := (@aer_fit_second_order R m 'I_l labels source first second c).
Local Notation sec f g G H := (equation G (B f g G H)).
Local Notation noDrift := (fun (_ : 'I_l) (_ : 'I_l) (_ : 'I_m) => zero).
Hypothesis tp : 0 <= t.

Variables (f : field) (G : base) (a : R).
Variables (s : int) (d0 : nat) (b v z : coeff) (B0 C0 Z U A0 amp : R).
Local Notation H := ((1+m%:R)^+2*(1+B0)+1).
Local Notation eps := (K a).
Local Notation auxiliary := (`|s|+d0%:Z+4).
Local Notation budget := (@aer_fit_interior_budget R m labels B0 eps C0).
Local Notation cost := (@aer_fit_interior_cost R budget d0).
Local Notation sq b := (mul b b).
Local Notation restrict := (@aer_fit_cut_system R m 'I_l).
Local Notation jac := (sec f f G G).
Local Notation size := (cost.1*(A0+2*(H*U))).
Local Notation loss := (2*(H*U)).
Hypotheses (unit0 : b 0 = 1) (small : H*(#|labels|%:R*eps) <= 1/2)
  (bottom : `|s|+2 <= t) (top : s+d0%:Z = t+2)
  (ep : 0 <= eps) (fc : S (t+2) f a) (gf : measureG (A f) G a)
  (bb : W t b B0) (vc : W auxiliary v C0)
  (zc : W `|s-2| z Z) (off : mul v b = zero) (inside : mul v z = v)
  (amp0 : 0 <= amp <= 1) (up : 0 <= U) (ap : 0 <= A0).


(** Source for [aer_fit_linear_improve]: blueprint eq:ce:moment.
    Correct the weak error by the inverse of the perturbed
    Laplacian. The resulting solution is smooth on the
    inner patch. The correction at negative order costs
    two powers of the displacement. *)
Theorem aer_fit_linear_improve (u : field) :
  S s u (A0*amp) ->
  S (s-2) (restrict z (jac u)) (U*amp^+2) ->
  exists h, [ /\ 0 <= size, S (t+2) h (size*amp) &
    forall w0 D0, W auxiliary w0 D0 -> mul w0 v = w0 ->
      S s (restrict w0 (diff u h)) (D0*loss*amp^+2) /\
      forall r, mul (sq (sq w0)) (jac h r) = zero ].
Proof.
move=> uc weak.
have [lo hi] := andP amp0.
have order : s+d0%:Z-2 <= t by rewrite top addrK.
have cc := aer_fit_secant_bound tp fc fc gf gf.
have [h [cp hc local]] := @aer_fit_improve R m 'I_l labels source first second
  (coeff0 f f G G) b B0 eps unit0 small s d0 t v C0 bottom order ep cc bb vc
  u z (A0*amp) (U*amp^+2) Z (mulr_ge0 ap lo) (mulr_ge0 up (sqr_ge0 _)) uc zc
  off inside weak.
have bp := aer_fit_wiener_nonnegative bb.
have hp : 0 <= H := addr_ge0 (mulr_ge0 (sqr_ge0 _) (addr_ge0 ler01 bp)) ler01.
have lp : 0 <= loss := mulr_ge0 (ler0n R 2) (mulr_ge0 hp up).
have one : amp^+2 <= amp
  by rewrite expr2; apply: le_trans (ler_wpM2l lo hi) _; rewrite mulr1.
have eqn : 2*(H*(U*amp^+2)) = loss*amp^+2 by ring.
rewrite top eqn in hc.
have le : cost.1*(A0*amp+loss*amp^+2) <= size*amp.
  apply: le_trans (ler_wpM2l cp (lerD (le_refl _) (ler_wpM2l lp one))) _.
  by rewrite -mulrDl mulrA.
exists h; split.
- exact (mulr_ge0 cp (addr_ge0 ap lp)).
- by move=> r; exact (aer_fit_wiener_order (le_refl _) le (hc r)).
rewrite eqn in local.
move=> w0 D0 wc hit; rewrite -mulrA.
exact (local w0 D0 wc hit).
Qed.
End FitLinearImprove.
