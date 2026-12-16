(** OpenAI (2026), Lemma 7.1. One correction of the comparison graph *)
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
From OpenAI2026aer Require Import FitMinimalEquation FitConjugate FitStar FitRealIteration
  FitLinearStep FitUpdate.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitUpdateStep.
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

Local Notation pair := (@aer_fit_linear_cost R m l a d0 B0 C0 D0 D1 eps U0).
Local Notation U := pair.1.
Local Notation J0 := pair.2.
Local Notation pairs := (#|labels|%:R:R).
Local Notation price := (2*(H*(pairs*(K1 a*U)*U))).
Local Notation real := (@aer_fit_real_system R m 'I_l).
Local Notation star := (@aer_fit_conjugate R m).
Local Notation add f g := (fun j k => f j k+g j k).
Local Notation sub0 a b := (fun k => a k-b k).
Local Notation P1 := (@aer_fit_nonlinear R m l).
Variables (Q0 X Y A1 B1 : R).


(** Source for [aer_fit_update_cost]: blueprint eq:ce:moment.
    The two bounds concern the change of graph in the
    strong norm and the new first moment in the weak norm. *)
Definition aer_fit_update_cost :=
  (U+price, B1*(Y+Q0*J0+U*X+price*A1)).
Local Notation update := aer_fit_update_cost.
Variables (b v z w0 mass e : coeff) (h : field) (amp Z0 W0 : R).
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

Variables (y : R) (x u0 : coeff) (h0 : field).
Hypotheses (ap : 0 <= a) (rb : star b = b)
  (slope0 : M*(L0*(a*a)) <= 1/2)
  (room : y+update.1*amp <= a) (rf : real f)
  (xc : W auxiliary x B1) (xt : W t x B1) (xv : mul x v = x)
  (rx : star x = x) (offx : mul (fourth x) b = zero)
  (old : forall r, mul (fourth x) (P1 f G r) = zero)
  (prior : S (t+2) f y)
  (uc : W s u0 A1) (hc0 : S s h0 (A1*amp))
  (ru : star u0 = u0) (rh : real h0)
  (xinverse : mul x (mul mass e) = x)
  (near : W s (mul x (sub0 u0 mass)) (B1*X*amp))
  (height : forall r, W s (mul x (sub0 (h0 r) (h r))) (B1*Y*amp^+2)).

(** Source for [aer_fit_update_step]: blueprint eq:ce:moment.
    Replacing the displacement first by a Jacobi field
    and then by a minimal graph costs at most two powers
    of the amplitude in the weak norm. *)
Theorem aer_fit_update_step :
  exists c D, [ /\ S (t+2) c (update.1*amp), real c,
    measureG (A (add f c)) D a, S (t+2) (add f c) a &
    (forall r, mul (fourth x) (P1 (add f c) D r) = zero) /\
    forall r, W s (mul x (sub0 (h0 r) (mul (c r) u0))) (update.2*amp^+2) ].
Proof.
have [g [up strong local]] := @aer_fit_linear_step R m l t tp f G a s d0 B0 C0 D0 D1
  eps U0 b v z w0 mass e h amp Q0 Z0 W0 fc gf ep db zb ac hc zc ec wc inverse
  inside density moment weak unit0 small bottom top kp bb vc off inner amp0.
have [close lin] := local x B1 xc xv.
have pos : 0 <= K1 a.
  by rewrite /K1 !addr_ge0 ?mulr_ge0 ?exprn_ge0 ?ler0n.
have np := mulr_ge0 (mulr_ge0 (ler0n R #|labels|) (mulr_ge0 pos up)) up.
have hp : 0 <= H := addr_ge0 (mulr_ge0 (sqr_ge0 _)
  (addr_ge0 ler01 (aer_fit_wiener_nonnegative bb))) ler01.
have pp := mulr_ge0 (ler0n R 2) (mulr_ge0 hp np).
have low : `|s| <= t by apply: le_trans _ bottom; rewrite lerDl.
have mc := aer_fit_wiener_order low (le_refl _) ac.
have ec0 := aer_fit_wiener_order low (le_refl _) ec.
have bc r := aer_fit_wiener_order (le_trans (ler_norm _) low) (le_refl _) (hc r).
exact (@aer_fit_update R m l t tp a y U amp b B0 ap up pp amp0 unit0 rb bb
  small slope0 room f g G fc gf rf strong x B1 xt rx offx old lin prior
  s u0 mass e h0 h A1 (A1*amp) D1 J0 X Y Q0 (D0*amp)
  low uc hc0 mc bc ec0 ru rh xinverse near height close).
Qed.
End FitUpdateStep.
