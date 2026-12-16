(** OpenAI (2026), Lemma 7.1. From the Jacobi equation to an exact minimal graph *)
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
  FitRealOperator FitGraphReality FitMinimalError FitCorrection.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitMinimalCorrection.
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
Variables (a y u : R) (b : coeff) (Z : R).
Local Notation H0 := ((1+m%:R)^+2*(1+Z)+1).
Local Notation pairs := (#|labels|%:R:R).
Local Notation err := (pairs*(K1 a*u)*u).
Local Notation price := (2*(H0*err)).
Local Notation size0 := (pairs*K a).
Local Notation add f g := (fun j k => f j k+g j k).
Hypotheses (ap : 0 <= a) (up : 0 <= u)
  (unit0 : b 0 = 1) (realb : star b = b)
  (bb : W t b Z) (small : H0*size0 <= 1/2)
  (slope0 : M*(L0*(a*a)) <= 1/2)
  (room : y+price <= a).
Variables (f g : field) (H : base).
Hypotheses (fc : S (t+2) f y) (gc : S (t+2) g a)
  (hg : measureG (A g) H a) (rf : real f) (rg : real g)
  (change : S (t+2) (diff f g) u).
Local Notation rhs := (sec g g H H (diff f g)).


(** Source for [aer_fit_minimal_correction]: blueprint ce:fit.
    Start from the graph f=g+v. The prescribed equation
    consists of the value at g and its differential on v.
    The correction has size quadratic in v. The extra bump
    vanishes on the interior ball. *)
Theorem aer_fit_minimal_correction :
  exists w G, [ /\ S (t+2) w price, real w,
    S (t+2) (add f w) a, measureG (A (add f w)) G a &
    forall j k, P (add f w) G j k-P g H j k-rhs j k = -(w j 0*b k) ].
Proof.
have pos : 0 <= K1 a.
  by rewrite /K1 !addr_ge0 ?mulr_ge0 ?exprn_ge0 ?ler0n.
have ep := mulr_ge0 (mulr_ge0 (ler0n R #|labels|) (mulr_ge0 pos up)) up.
have hp : 0 <= H0 := addr_ge0 (mulr_ge0 (sqr_ge0 _)
  (addr_ge0 ler01 (aer_fit_wiener_nonnegative bb))) ler01.
have pp := mulr_ge0 (ler0n R 2) (mulr_ge0 hp ep).
have bound w (wc : S (t+2) w price) : S (t+2) (add f w) a.
  by move=> j; exact (aer_fit_wiener_order (le_refl _) room
    (aer_fit_wiener_add (fc j) (wc j))).
have supply w : exists G, S (t+2) w price -> measureG (A (add f w)) G a.
  case: (pselect (S (t+2) w price))=> wc; last by exists H.
  have [G hit] := aer_fit_metric_exists tp (aer_fit_slope_bound (bound w wc)) slope0.
  by exists G.
have [Y metric] := choice supply.
pose F0 (w : field) := diff (diff (P (add f w) (Y w)) (P g H)) rhs.
have zc : S (t+2) Zero price.
  by move=> j; exact (aer_fit_wiener_order (le_refl _) pp (@aer_fit_wiener_zero R m _)).
have init : S t (F0 Zero) err.
  have same : add f Zero = f by apply: funext=> j; apply: funext=> k; rewrite addr0.
  have at0 := metric Zero zc.
  have low := bound Zero zc.
  rewrite same in at0 low.
  rewrite /F0 same.
  exact (aer_fit_linearisation_error tp low gc at0 hg ap up change).
have lip w z U (wc : S (t+2) w price) (zc' : S (t+2) z price)
    (diff0 : S (t+2) (diff w z) U) :
    S t (fun j k => F0 w j k-F0 z j k-lap (diff w z j) k) (size0*U).
  have same : diff (add f w) (add f z) = diff w z
    by apply: funext=> j; apply: funext=> k; ring.
  have hit : S (t+2) (diff (add f w) (add f z)) U by rewrite same.
  have le := aer_fit_nonlinear_difference tp (bound w wc) (bound z zc')
    (metric w wc) (metric z zc') hit.
  move=> j.
  have low := le j.
  have samej := congr1 (fun y : field => y j) same.
  rewrite samej in low.
  have eqn : (fun k => F0 w j k-F0 z j k-lap (diff w z j) k) =
      (fun k => P (add f w) (Y w) j k-P (add f z) (Y z) j k-lap (diff w z j) k)
    by apply: funext=> k; rewrite /F0; ring.
  by rewrite eqn.
have preserve w (wc : S (t+2) w price) (rw : real w) : real (F0 w).
  have rc : real (add f w) by move=> j; rewrite aer_fit_star_add (rf j) (rw j).
  have rd : real (diff f g) by move=> j; rewrite aer_fit_star_subtract (rf j) (rg j).
  have r1 := aer_fit_real_nonlinear tp (bound w wc) (metric w wc) rc.
  have r2 := aer_fit_real_nonlinear tp gc hg rg.
  have r3 := aer_fit_real_secant tp gc gc hg hg rg rg change rd.
  by move=> j; rewrite /F0 !aer_fit_star_subtract (r1 j) (r2 j) (r3 j).
have [w [wc rw solve]] := @aer_fit_correction R m 'I_l t b Z size0 err
  unit0 realb bb small ep F0 init lip preserve.
by exists w,(Y w); split=> //; [exact (bound w wc)|exact (metric w wc)].
Qed.
End FitMinimalCorrection.
