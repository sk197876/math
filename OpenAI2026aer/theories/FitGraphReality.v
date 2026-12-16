(** OpenAI (2026), Lemma 7.1. Reality of the graph equations *)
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
  FitRealOperator.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitGraphReality.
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


(** Source for [aer_fit_graph_slope_real]: blueprint ce:fit.
    First and second derivatives of a real graph are real. *)
Lemma aer_fit_graph_slope_real f :
  real f -> realM (A f) /\ forall j, realM (D f j).
Proof.
move=> rf; split.
- by move=> i j; rewrite /A aer_fit_star_derivative (rf i).
by move=> i j k; rewrite /D !aer_fit_star_derivative (rf i).
Qed.

(** Source for [aer_fit_graph_metric_real]: blueprint ce:fit.
    Subtracting the identity preserves the real form. *)
Lemma aer_fit_graph_metric_real G :
  realM G -> realM (sub G (@Id m)).
Proof.
move=> fixed i j.
have uc := @aer_fit_matrix_unit_bound R m t m i j.
have unit0 : star (Id i j) = Id i j.
  apply: (proj2 (aer_fit_real_identity tp uc))=> x _.
  rewrite /Id aer_fit_value_constant.
  case: (i == j)=> /=.
  - by rewrite -[1](@rmorph1 _ _ emb) conjugate_real.
  change (conjugate (0:C) = 0).
  by rewrite -[0](@rmorph0 _ _ emb) conjugate_real.
by rewrite aer_fit_star_subtract (fixed i j) unit0.
Qed.

(** Source for [aer_fit_graph_drift_real]: blueprint ce:fit.
    Each term of the drift is a matrix product of real fields. *)
Lemma aer_fit_graph_drift_real f g G H a :
  S (t+2) f a -> S (t+2) g a ->
  measureG (A f) G a -> measureG (A g) H a ->
  real f -> real g -> forall j, realM (B f g G H j).
Proof.
move=> fc gc gf hg rf rg j.
have [first0 _] := aer_fit_graph_slope_real rf.
have [second0 hess] := aer_fit_graph_slope_real rg.
have fa := aer_fit_slope_bound fc.
have ga := aer_fit_slope_bound gc.
have hh := aer_fit_hessian_bound j gc.
have rG := aer_fit_metric_real tp fa first0 gf.
have rH := aer_fit_metric_real tp ga second0 hg.
have [cg _ _] := gf.
have [ch _ _] := hg.
have one := aer_fit_matrix_real_product tp ch hh rH (hess j).
have inner := aer_fit_matrix_product_bound tp ch hh.
have two := aer_fit_matrix_real_product tp inner cg one rG.
have dc := aer_fit_matrix_product_bound tp inner cg.
pose Y := mm (mm H (D g j)) G.
have dt : MB t (tr Y) (M*(M*(2*a)*2)) by move=> i k; exact (dc k i).
have rt : realM (tr Y) by move=> i k; exact (two k i).
have left := aer_fit_matrix_real_product tp fa dt first0 rt.
have right := aer_fit_matrix_real_product tp ga dc second0 two.
by move=> i k; rewrite /B /drift aer_fit_star_add (left i k) (right i k).
Qed.

(** Source for [aer_fit_real_graph_equation]: blueprint ce:fit.
    The operator with these real coefficients preserves real
    distributions at every available order. *)
Lemma aer_fit_real_graph_equation G Y a f U :
  MB t (sub G (@Id m)) a -> (forall j, MB t (Y j) a) ->
  realM G -> (forall j, realM (Y j)) ->
  S (t+2) f U -> real f -> real (equation G Y f).
Proof.
move=> cap one fixed two fc rf.
have cc := aer_fit_graph_coefficient_bound cap one.
have smooth j r : W `|t| (coeffs (sub G (@Id m)) Y j r) a
  by rewrite (ger0_norm tp); exact (cc _ _).
apply: (@aer_fit_real_operator R m 'I_l labels source first second
  _ t a smooth _ f U fc rf).
move=> j [p0|p0] /=.
- exact (aer_fit_graph_metric_real fixed _ _).
by rewrite aer_fit_star_negative (two _ _ _).
Qed.

(** Source for [aer_fit_real_nonlinear]: blueprint ce:fit.
    The nonlinear equation is real on real graphs. *)
Lemma aer_fit_real_nonlinear f G a :
  S (t+2) f a -> measureG (A f) G a -> real f -> real (P f G).
Proof.
move=> fc gf rf.
have fixed := aer_fit_metric_real tp (aer_fit_slope_bound fc)
  (aer_fit_graph_slope_real rf).1 gf.
have [principal _] := aer_fit_secant_bounds tp fc fc gf gf.
have bd j : MB t (noDrift j) (K a).
  move=> i h.
  have le := aer_fit_wiener_nonnegative (principal h h).
  exact (aer_fit_wiener_order (le_refl _) le (@aer_fit_wiener_zero R m t)).
apply: (aer_fit_real_graph_equation principal bd fixed _ fc rf).
by move=> j i h; exact (@aer_fit_star_zero R m).
Qed.

(** Source for [aer_fit_real_secant]: blueprint ce:fit.
    In particular, the Jacobi equation on a real graph
    preserves the real form. *)
Lemma aer_fit_real_secant f g G H a v U :
  S (t+2) f a -> S (t+2) g a ->
  measureG (A f) G a -> measureG (A g) H a ->
  real f -> real g -> S (t+2) v U -> real v ->
  real (sec f g G H v).
Proof.
move=> fc gc gf hg rf rg vc rv.
have fixed := aer_fit_metric_real tp (aer_fit_slope_bound fc)
  (aer_fit_graph_slope_real rf).1 gf.
have [principal lower] := aer_fit_secant_bounds tp fc gc gf hg.
have rY := aer_fit_graph_drift_real fc gc gf hg rf rg.
exact (aer_fit_real_graph_equation principal lower fixed rY vc rv).
Qed.
End FitGraphReality.
