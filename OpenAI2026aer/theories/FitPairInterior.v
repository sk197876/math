(** OpenAI (2026), Lemma 7.1. The quadratic interior estimate for the difference of two fits *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitResolvent FitMonomial FitValueSum FitMatrix FitLaplacian FitIteration FitSecondOrder
  FitGraphJets FitEllipticMap FitGraphOperator FitMetric FitDrift
  FitGramFormula FitSecantFormula FitGraphTrace FitGraphSecant FitIdentity FitMinimalEquation.
From Federer Require Import GrassmannAbbreviations.
From OpenAI2026aer Require Import FitMinimalError.
From OpenAI2026aer Require Import FitPairEquation FitPairGain FitPairPrice FitCutoffs
  FitRelations FitOrders FitSystemInterior FitBootstrap FitHomogeneous FitRows.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitPairInterior.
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
Variables (l j : nat).
Local Notation t := j%:Z.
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

Local Notation P := (@aer_fit_nonlinear R m l).
Local Notation pairs := (#|labels|%:R:R).
Local Notation L1 := (@aer_fit_graph_operator R m l).
Variables (f g : field) (G H : base) (a : R).
Hypotheses (fc : S (t+2) f a) (gc : S (t+2) g a)
  (gf : measureG (A f) G a) (hg : measureG (A g) H a).
Local Notation C0 := (coeff0 f g G H).
Local Notation C1 := (coeff0 g g H H).
Local Notation Q := (sec f g G H).
Local Notation Q0 := (sec g g H H).
Variables (rho : R) (cuts : nat -> coeff) (b : coeff) (B0 : R).
Local Notation n := (@aer_fit_gain_order m j).
Local Notation d0 := (@aer_fit_cutoff_order m j).
Local Notation q := ((m+2)%:Z).
Local Notation H0 := ((1+m%:R)^+2*(1+B0)+1).
Local Notation z := (cuts 56%N).
Local Notation w0 := (cuts 40%N).
Local Notation r := (cuts 16%N).
Local Notation bigZ := (cuts 88%N).
Local Notation budget := (@aer_fit_interior_budget R m labels B0 (K a) (B0*B0*(B0*B0))).
Local Notation cost := (@aer_fit_interior_cost R budget n).
Local Notation restrict := (@aer_fit_cut_system R m 'I_l).
Variables (u m0 e : coeff) (U A0 D0 X Y h : R).
Local Notation delta := (fun k => u k-m0 k).
Local Notation overlap r0 := (forall i, W (-q) (mul r0 (mul (diff f g i) u)) (Y*h^+2)).
Local Notation price := (@aer_fit_pair_price R cost.1 D0 B0 X Y (a+a)).
Local Notation solved z0 := (forall i, mul z0 (P f G i) = zero /\ mul z0 (P g H i) = zero).
Hypotheses (order : (m+4 <= j)%N) (rp : 0 < rho)
  (family : @aer_fit_cutoffs R m d0 rho cuts b B0)
  (ap : 0 <= a) (small : H0*(pairs*K a) <= 1/2)
  (uc : W (-q) u U) (ac : W q m0 A0) (ec : W q e D0)
  (inv : mul bigZ (mul m0 e) = bigZ)
  (gap : W (-q) (mul bigZ delta) (X*h))
  (xp : 0 <= X) (yp : 0 <= Y) (hp : 0 <= h <= 1).


(** Source for [aer_fit_pair_interior]: blueprint eq:ce:overlap.
    Apply the two interior estimates to the secant system.
    The same coefficient bound as in the construction of
    one fit controls this system. *)
Theorem aer_fit_pair_interior :
  overlap z -> overlap w0 -> solved z -> solved w0 ->
  exists h0, S (t+2) h0 (price*h^+2) /\ restrict r h0 = restrict r (diff f g).
Proof.
move=> wide inner first0 second0.
have tp : 0 <= t by [].
have [bot _ _ _ [_ cap]] := @aer_fit_orders m j order.
have norm : `|-q| = q by rewrite normrN ger0_norm.
rewrite norm in bot.
have low : t <= d0%:Z by apply: le_trans _ cap; rewrite lerDl.
have diff0 : S q (diff f g) (a+a).
  have le : q <= t+2.
    apply: le_trans (le_trans _ bot) _; by rewrite lerDl.
  move=> i; exact (aer_fit_wiener_order le (le_refl _)
    (aer_fit_wiener_subtract (fc i) (gc i))).
have eqn i (ik : (i < 128)%N) (both : solved (cuts i)) :
    forall k, mul (cuts i) (Q (diff f g) k) = zero.
  have hi : `|t| <= d0%:Z by rewrite (ger0_norm tp).
  have bd := (@aer_fit_cutoff_under R m d0 rho cuts b B0 family i _ ik hi).1.
  exact (@aer_fit_pair_equation R m l t tp f g G H a fc gc gf hg _ _ bd
    (fun k => (both k).1) (fun k => (both k).2)).
have kp : 0 <= K a by rewrite /K addr_ge0 ?mulr_ge0 ?exprn_ge0 ?ler0n.
have pos := mulr_ge0 yp (sqr_ge0 h).
have [h0 [c0 hc same]] := @aer_fit_pair_gain R m 'I_l labels source first second C0
  b B0 (K a) (aer_fit_cutoff_bump_unit family) small j rho cuts u m0 e U A0 D0
  (X*h) (Y*h^+2) (a+a) order rp family kp (aer_fit_secant_bound tp fc gc gf hg)
  uc ac ec inv gap pos (addr_ge0 ap ap) _ diff0 wide inner
  (eqn 56%N isT first0) (eqn 40%N isT second0).
have le := @aer_fit_pair_quadratic R cost.1 D0 B0 X Y (a+a) h c0
  (aer_fit_wiener_nonnegative ec) (ltW (aer_fit_cutoff_price family)) xp yp hp.
exists h0; split=> // i; exact (aer_fit_wiener_order (le_refl _) le (hc i)).
Qed.
End FitPairInterior.
