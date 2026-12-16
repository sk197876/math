(** OpenAI (2026), Lemma 7.1. The local minimal graph with the prescribed linear part *)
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
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitGraphRepair.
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
  (room : y+u+price <= a).
Variables (g v : field) (H : base).
Hypotheses (gc : S (t+2) g a)
  (hg : measureG (A g) H a) (rg : real g)
  (vc : S (t+2) v u).
Local Notation Re := (@aer_fit_real_part R m).
Local Notation av := (fun j => Re (v j)).
Local Notation rhs := (sec g g H H).
Local Notation c := (coeff0 g g H H).
Local Notation size r := (M*r+pairs*K a*r).


(** Source for [aer_fit_average_jacobi]: blueprint ce:fit.
    Only the real part of the linear correction is needed.
    The homogeneous equation survives this projection. *)
Lemma aer_fit_average_jacobi z Z0 :
  W `|t| z Z0 -> star z = z ->
  (forall j, mul z (rhs v j) = zero) ->
  S t (rhs av) (size u) /\ forall j, mul z (rhs av j) = zero.
Proof.
move=> zc zr local.
have fixed := aer_fit_metric_real tp (aer_fit_slope_bound gc)
  (aer_fit_graph_slope_real rg).1 hg.
have realB := aer_fit_graph_drift_real tp gc gc hg hg rg rg.
have realc j r : star (c j r) = c j r.
  case: r=> [p|p] /=.
  - exact (aer_fit_graph_metric_real tp fixed _ _).
  by rewrite aer_fit_star_negative (realB _ _ _).
have bound := aer_fit_secant_bound tp gc gc hg hg.
have smooth j r : W `|t| (c j r) (K a)
  by rewrite (ger0_norm tp); exact (bound _ _).
have cap := @aer_fit_operator_bound R m 'I_l labels source first second c
  (K a) t smooth.
have ac j := aer_fit_real_part_bound (vc j).
split; first exact (cap _ _ ac).
exact (@aer_fit_average_vanish R m 'I_l labels source first second c t
  (K a) smooth realc z v Z0 u zc zr vc (cap _ _ vc) local).
Qed.

(** Source for [aer_fit_graph_repair]: blueprint ce:fit.
    Add the real part of the displacement and correct it
    by a term quadratic in its size. The graph is minimal
    wherever the equation for the displacement holds and
    the fixed exterior bump vanishes. *)
Theorem aer_fit_graph_repair z Z0 :
  S (t+2) g y -> W `|t| z Z0 -> star z = z ->
  mul z b = zero -> (forall j, mul z (P g H j) = zero) ->
  (forall j, mul z (rhs v j) = zero) ->
  exists w G, [ /\ S (t+2) w price, real w,
    S (t+2) (add (add g av) w) a,
    measureG (A (add (add g av) w)) G a &
    forall j, mul z (P (add (add g av) w) G j) = zero ].
Proof.
move=> smallg zc zr off old correction.
have [avgcap avg0] := aer_fit_average_jacobi zc zr correction.
have ac j := aer_fit_real_part_bound (vc j).
pose f := add g av.
have fc : S (t+2) f (y+u) by move=> j; exact (aer_fit_wiener_add (smallg j) (ac j)).
have rf : real f.
  by move=> j; rewrite /f aer_fit_star_add (rg j) aer_fit_real_part_real.
have change : diff f g = av.
  by apply: funext=> j; apply: funext=> k; rewrite /f addrAC subrr add0r.
have delta : S (t+2) (diff f g) u by rewrite change.
have [w [G [wc rw full metric eqn]]] := @aer_fit_minimal_correction R m l t
  tp a (y+u) u b Z ap up unit0 realb bb small slope0 room f g H fc gc hg rf rg delta.
exists w, G; split=> // j.
have lhs := aer_fit_nonlinear_bound tp full metric j.
have prior := aer_fit_nonlinear_bound tp gc hg j.
pose res := diff (diff (P (add f w) G) (P g H)) (rhs av).
have same : res j = (fun k => (-w j 0)*b k).
  apply: funext=> k; have step := eqn j k.
  by rewrite change -mulNr in step.
have done : mul z (res j) = zero.
  rewrite same (aer_fit_multiply_scale _ zc bb) off.
  by apply: funext=> k; rewrite mulr0.
rewrite /res (aer_fit_multiply_subtract zc (aer_fit_wiener_subtract lhs prior) (avgcap j))
  (aer_fit_multiply_subtract zc lhs prior) (old j) (avg0 j) in done.
apply: funext=> k; have result := congr1 (fun c0 => c0 k) done.
by rewrite /= !subr0 in result.
Qed.
End FitGraphRepair.
