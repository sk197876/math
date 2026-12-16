(** OpenAI (2026), Lemma 7.1. The real update of the comparison graph *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitAlgebraLaws FitResolvent FitMonomial FitValueSum FitMatrix FitLaplacian FitIteration FitSecondOrder
  FitGraphJets FitEllipticMap FitGraphOperator FitMetric FitDrift
  FitGramFormula FitSecantFormula FitGraphTrace FitGraphSecant FitIdentity FitMinimalEquation FitMetricReal FitConjugate FitStar FitRealIteration
  FitRealOperator FitGraphReality FitMinimalError FitCorrection FitMinimalCorrection FitRealPart FitRepair.
From Federer Require Import GrassmannAbbreviations.
From OpenAI2026aer Require Import FitGraphRepair FitLinearReplacement.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitUpdate.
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
Local Notation P := (@aer_fit_nonlinear R m l).
Local Notation star := (@aer_fit_conjugate R m).
Local Notation real := (@aer_fit_real_system R m 'I_l).
Local Notation realM := (@aer_fit_real_matrix R m).

Variables (a y U amp : R) (b : coeff) (Z : R).
Local Notation H0 := ((1+m%:R)^+2*(1+Z)+1).
Local Notation pairs := (#|labels|%:R:R).
Local Notation price := (2*(H0*(pairs*(K1 a*U)*U))).
Local Notation size0 := (pairs*K a).
Local Notation add f g := (fun j k => f j k+g j k).
Local Notation sub0 a b := (fun k => a k-b k).
Local Notation plus0 a b := (fun k => a k+b k).
Local Notation sq b := (mul b b).
Local Notation fourth b := (sq (sq b)).
Hypotheses (ap : 0 <= a) (up : 0 <= U) (pc : 0 <= price) (amp0 : 0 <= amp <= 1)
  (unit0 : b 0 = 1) (realb : star b = b)
  (bb : W t b Z) (small : H0*size0 <= 1/2)
  (slope0 : M*(L0*(a*a)) <= 1/2)
  (room : y+(U+price)*amp <= a).
Variables (g v : field) (H : base).
Hypotheses (gc : S (t+2) g a)
  (hg : measureG (A g) H a) (rg : real g)
  (vc : S (t+2) v (U*amp)).
Local Notation Re := (@aer_fit_real_part R m).
Local Notation av := (fun j => Re (v j)).
Local Notation rhs := (sec g g H H).
Variable w0 : coeff.
Variable B0 : R.
Hypotheses (wc : W t w0 B0) (rw : star w0 = w0)
  (off : mul (fourth w0) b = zero)
  (old : forall r, mul (fourth w0) (P g H r) = zero)
  (lin : forall r, mul (fourth w0) (rhs v r) = zero)
  (prior : S (t+2) g y).


(** Source for [aer_fit_correct_update]: blueprint eq:ce:moment.
    The nonlinear correction has size bounded by a fixed
    constant times the square of the amplitude. *)
Lemma aer_fit_correct_update :
  exists w G, [ /\ S (t+2) w (price*amp^+2), real w,
    S (t+2) (add (add g av) w) a,
    measureG (A (add (add g av) w)) G a &
    forall r, mul (fourth w0) (P (add (add g av) w) G r) = zero ].
Proof.
have [lo hi] := andP amp0.
have one : amp^+2 <= amp
  by rewrite expr2; apply: le_trans (ler_wpM2l lo hi) _; rewrite mulr1.
have price0 : 2*(H0*(pairs*(K1 a*(U*amp))*(U*amp))) = price*amp^+2 by ring.
have cap : y+U*amp+2*(H0*(pairs*(K1 a*(U*amp))*(U*amp))) <= a.
  rewrite price0; apply: le_trans (lerD (le_refl _) (ler_wpM2l pc one)) _.
  by rewrite -addrA -mulrDl.
have w2 := aer_fit_multiply_smooth tp wc wc.
have w4 := aer_fit_multiply_smooth tp w2 w2.
have ct : W `|t| (fourth w0) (B0*B0*(B0*B0)) by rewrite ger0_norm.
have stable z B (zc : W t z B) (rz : star z = z) : star (sq z) = sq z.
  have z0 : W `|t| z B by rewrite ger0_norm.
  by rewrite (aer_fit_conjugate_product z0 zc) rz.
have real4 := stable _ _ w2 (stable _ _ wc rw).
rewrite -price0.
exact (@aer_fit_graph_repair R m l t tp a y (U*amp) b Z ap (mulr_ge0 up lo)
  unit0 realb bb small slope0 cap g v H gc hg rg vc (fourth w0) _ prior ct
  real4 off old lin).
Qed.

Variables (s : int) (u mass e : coeff) (h b0 : field) (A0 D0 E0 J0 X Y A1 A2 : R).
Hypotheses (low : `|s| <= t) (uc : W s u A0) (hc : S s h D0)
  (mc : W `|s| mass A1) (bc : S s b0 A2) (ec : W `|s| e E0)
  (ru : star u = u) (rh : real h) (inverse : mul w0 (mul mass e) = w0)
  (near : W s (mul w0 (sub0 u mass)) (B0*X*amp))
  (height : forall r, W s (mul w0 (sub0 (h r) (b0 r))) (B0*Y*amp^+2))
  (close : forall r, W s (mul w0 (sub0 (mul e (b0 r)) (v r))) (B0*J0*amp^+2)).
Local Notation bill := (B0*(Y+A1*J0+U*X+price*A0)).

(** Source for [aer_fit_update]: blueprint eq:ce:moment.
    The new real graph is minimal on the inner patch and
    its projected first moment is quadratic in the preceding
    height bound. *)
Theorem aer_fit_update :
  exists c G, [ /\ S (t+2) c ((U+price)*amp), real c,
    measureG (A (add g c)) G a, S (t+2) (add g c) a &
    (forall r, mul (fourth w0) (P (add g c) G r) = zero) /\
    forall r, W s (mul w0 (sub0 (h r) (mul (c r) u))) (bill*amp^+2) ].
Proof.
have [w [G [bd fixed strong metric eqn]]] := aer_fit_correct_update.
have wt := aer_fit_wiener_order low (le_refl _) wc.
have two : t <= t+2 by rewrite lerDl.
have top := le_trans low two.
have [lo hi] := andP amp0.
have one : amp^+2 <= amp
  by rewrite expr2; apply: le_trans (ler_wpM2l lo hi) _; rewrite mulr1.
have le : U*amp+price*amp^+2 <= (U+price)*amp.
  by rewrite (mulrDl U price amp); exact (lerD (le_refl _) (ler_wpM2l pc one)).
exists (add av w), G.
have same : add g (add av w) = add (add g av) w by apply: funext=> r; apply: funext=> k; rewrite addrA.
rewrite same; split=> //.
- move=> r; exact (aer_fit_wiener_order (le_refl _) le
    (aer_fit_wiener_add (aer_fit_real_part_bound (vc r)) (bd r))).
- by move=> r; rewrite aer_fit_star_add aer_fit_real_part_real (fixed r).
split=> // r.
have vc0 := aer_fit_wiener_order top (le_refl _) (vc r).
have bd0 := aer_fit_wiener_order top (le_refl _) (bd r).
exact (@aer_fit_updated_moment R m s w0 u (h r) B0 A0 D0 wt uc (hc r)
  mass (b0 r) e (v r) (w r) A1 A2 E0 U X Y J0 price amp
  mc (bc r) ec vc0 bd0 rw ru (rh r) inverse near (height r) (close r)).
Qed.
End FitUpdate.
