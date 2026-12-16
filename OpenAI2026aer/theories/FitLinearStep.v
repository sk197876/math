(** OpenAI (2026), Lemma 7.1. The displacement and its smooth Jacobi field *)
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
From OpenAI2026aer Require Import FitRows FitBootstrap FitImprove FitHomogeneous FitLinearImprove FitLinearResidual.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitLinearStep.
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

Local Notation Z := (@aer_fit_graph_flux R m l f G).
Local Notation J := [the finType of 'I_l].
Local Notation flux := (@aer_fit_moment_flux R m G).
Local Notation L1 := (@aer_fit_density_laplacian R m G).
Local Notation P0 := (@aer_fit_jacobi R m J G (sub G (@Id m)) Z).
Local Notation sq b := (mul b b).
Local Notation fourth b := (sq (sq b)).
Local Notation times a b := (fun j => mul a (b j)).
Variables (s : int) (d0 : nat) (B0 C0 D0 D1 eps U0 : R).
Local Notation H := ((1+m%:R)^+2*(1+B0)+1).
Local Notation auxiliary := (`|s|+d0%:Z+4).
Local Notation budget := (@aer_fit_interior_budget R m labels B0 (K a) C0).
Local Notation cost := (@aer_fit_interior_cost R budget d0).
Local Notation restrict := (@aer_fit_cut_system R m 'I_l).
Local Notation jac := (sec f f G G).
Local Notation bill x := (D1*x+D1*x+#|J|%:R*(eps*(D1*x))).
Local Notation A0 := (`|D1*D0|).
Local Notation U := (`|D1*(M*(bill D0*U0))|).


(** Source for [aer_fit_linear_cost]: blueprint eq:ce:moment.
    The two constants bound the strong norm of the Jacobi
    field and the weak norm of the error, respectively. *)
Definition aer_fit_linear_cost :=
  (cost.1*(A0+2*(H*U)), 2*(H*U)).

Local Notation pair := aer_fit_linear_cost.
Variables (b v z w0 mass e : coeff) (h : field) (amp Q0 Z0 W0 : R).
Local Notation u := (times e h).
Hypotheses (fc : S (t+2) f a) (gf : measureG (A f) G a)
  (ep : 0 <= eps) (db : MB t (sub G (@Id m)) eps)
  (zb : forall r, MB (t-2) (Z r) eps)
  (ac : W t mass Q0) (hc : S t h (D0*amp)) (zc : W t z Z0)
  (ec : W t e D1) (wc : W t w0 W0)
  (inverse : mul z (mul mass e) = z) (inside : mul z w0 = z)
  (density : mul (fourth w0) (L1 mass) = zero)
  (moment : forall r, mul (fourth w0) (P0 h r) = zero)
  (weak : forall i, W (s-1) (mul (sq z) (flux mass i)) (U0*amp))
  (unit0 : b 0 = 1) (small : H*(#|labels|%:R*K a) <= 1/2)
  (bottom : `|s|+3 <= t) (top : s+d0%:Z = t+2)
  (kp : 0 <= K a) (bb : W t b B0) (vc : W auxiliary v C0)
  (off : mul v b = zero) (inner : mul v (sq z) = v)
  (amp0 : 0 <= amp <= 1).

(** Source for [aer_fit_linear_step]: blueprint eq:ce:moment.
    The density equation cancels the undifferentiated
    displacement. The remaining error has quadratic size.
    The interior estimate lifts the corrected displacement
    back to the full order of the graph. *)
Theorem aer_fit_linear_step :
  exists g, [ /\ 0 <= pair.1, S (t+2) g (pair.1*amp) &
    forall x K0, W auxiliary x K0 -> mul x v = x ->
      S s (restrict x (diff u g)) (K0*pair.2*amp^+2) /\
      forall r, mul (fourth x) (jac g r) = zero ].
Proof.
have bot : `|s|+2 <= t.
  apply: le_trans _ bottom; by rewrite lerD2l.
have low : `|s-1| <= t-2.
  rewrite lerBrDr; apply: le_trans (lerD (ler_normD _ _) (le_refl _)) _.
  by rewrite normrN normr1 -addrA.
have lo := le_trans (normr_ge0 _) low.
have mid : t <= t+2 by rewrite lerDl.
have fc0 r := aer_fit_wiener_order mid (le_refl _) (fc r).
have deriv := @aer_fit_linear_residual R m l (t-2) lo f G a.
rewrite subrK in deriv.
have res := deriv fc0 gf mass z e w0 h Q0 (D0*amp) Z0 D1 W0 eps
  ep db zb ac hc zc ec wc inverse inside density moment (s-1) (U0*amp) low weak.
have price : D1*(M*(bill (D0*amp)*(U0*amp))) <= U*amp^+2.
  rewrite (_ : _*(M*_) = D1*(M*(bill D0*U0))*amp^+2); last by ring.
  exact (ler_wpM2r (sqr_ge0 _) (ler_norm _)).
have le : s-2 <= s-1 by rewrite lerD2l lerN2.
have bound r := aer_fit_wiener_order le price (res r).
have weak0 : S s u (A0*amp).
  have low0 : s <= t.
    apply: le_trans (ler_norm _) _; apply: le_trans _ bot; by rewrite lerDl.
  have price0 : D1*(D0*amp) <= A0*amp.
    by rewrite mulrA; exact (ler_wpM2r (andP amp0).1 (ler_norm _)).
  move=> r; exact (aer_fit_wiener_order low0 price0 (aer_fit_multiply_smooth tp ec (hc r))).
have z2 := aer_fit_multiply_smooth tp zc zc.
have zlow : `|s-2| <= t.
  apply: le_trans (ler_normD _ _) _.
  by rewrite normrN [ `|2:int|]ger0_norm.
have z22 := aer_fit_wiener_order zlow (le_refl _) z2.
exact (@aer_fit_linear_improve R m l t tp f G a s d0 b v (sq z) B0 C0 _ U A0 amp
  unit0 small bot top kp fc gf bb vc z22 off inner amp0 (normr_ge0 _) (normr_ge0 _)
  u weak0 bound).
Qed.
End FitLinearStep.
