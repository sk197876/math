(** OpenAI (2026), Lemma 7.1. A single inverse metric for all projected equations *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitAssociative FitLeibniz FitCommuting FitSecondOrder FitAbsorb FitLocality FitEqual FitBalance FitMomentTensor
  FitJacobi FitJacobiExpansion FitMomentOperator FitResolvent FitEllipticMap FitSystemInterior
  FitRows FitBootstrap FitHomogeneous FitApproximation.
From OpenAI2026aer Require Import FitProjected FitDensityRule FitProjectedMass FitProjectedFlux
  FitFields FitProjectedData.
From OpenAI2026aer Require Import FitProjectedPair FitPairFlux.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm.
From OpenAI2026aer Require Import FitCharacter FitEvaluation FitRecovery FitPairSolution FitPairAnchor.
From OpenAI2026aer Require Import FitMatrix FitMetric FitGraphJets FitGraphOperator FitDrift
  FitGraphSecant FitGraphFlux FitMinimalEquation FitConjugate FitStar FitRealIteration
  FitLinearResidual FitSmallSlope FitChoice.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitSmallGraph.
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
Local Notation add a b := (fun k => a k+b k).
Local Notation sub a b := (fun k => a k-b k).
Local Notation sq z := (mul z z).
Variable l : nat.
Local Notation J := [the finType of 'I_l].
Local Notation field := (J -> coeff).
Local Notation flow := (J -> 'I_m -> coeff).
Local Notation drift := (J -> J -> 'I_m -> coeff).
Local Notation F0 := (@aer_fit_admits R m).
Local Notation E := (@aer_fit_equal R m).
Local Notation S := (@aer_fit_system R m J).
Local Notation M := (m%:R : R).
Local Notation Y := (#|J|%:R : R).

Local Notation tensor := (J -> 'I_m -> 'I_m -> coeff).
Local Notation plust a b := (fun r i j => add (a r i j) (b r i j)).
Local Notation plusf a b := (fun r i => add (a r i) (b r i)).

Local Notation pair := (('I_m * 'I_m)%type).
Local Notation labels :=
  ([the finType of ((pair * (bool*bool)) + ((J * pair) * bool))%type]).
Local Notation base := ('I_m -> 'I_m -> coeff).
Local Notation cst := (@aer_fit_constant R m).

Local Notation J1 := [the finType of 'I_1].
Local Notation single :=
  ([the finType of ((pair * (bool*bool)) + ((J1 * pair) * bool))%type]).
Local Notation labels0 := ([the finType of (('I_m * 'I_m)+('I_m * 'I_l))%type]).
Local Notation K := (@aer_fit_secant_size R m l).
Local Notation L0 := (l%:R:R).
Local Notation delta a := (M*(L0*(a*a)*2)).
Local Notation size a := (M*(a*(M*(2*a)))).

Variables (T : int) (n : nat) (B A inner : R).
Local Notation H0 := ((1+m%:R)^+2*(1+B)+1).
Local Notation s := (-((m+2)%:Z)).
Local Notation sizes eps := (@aer_fit_pair_cost R m l eps n B B A).
Local Notation loss eps := (B*(sizes eps).1.2).
Local Notation gradient eps := (B*B*(M*(A+loss eps))).
Local Notation anchor eps := (@aer_fit_pair_anchor R m s (T+1) (sizes eps).1.1 B
  inner (loss eps) (gradient eps)).
Variables (eps limit alpha : R) (f : field).
Local Notation top := (T+1).
Local Notation metric := (@aer_fit_metric R m l).
Local Notation slope := (@aer_fit_slope R m l f).
Local Notation D G i j := (sub (G i j) (cst (i == j)%:R)).
Local Notation Z G := (@aer_fit_graph_flux R m l f G).
Hypotheses (tp : 0 <= T) (small : @aer_fit_parameters R m l T n B A inner eps limit alpha)
  (fc : S (top+2) f alpha).


(** Source for [aer_fit_small_metric]: blueprint ce:fit.
    Only one derivative is lost in estimating the slope.
    This leaves an extra derivative for the metric in
    the double divergence. *)
Lemma aer_fit_small_metric : exists G, metric (T+2) slope G alpha.
Proof.
have pos := addr_ge0 tp (ler0n _ 2).
apply: (@aer_fit_metric_exists R m l (T+2) pos slope alpha);
  last exact (aer_fit_inverse_small small).
move=> r i; apply: aer_fit_differentiation_bound.
rewrite (_ : T+2+1 = top+2); last by ring.
exact (fc r).
Qed.

(** Source for [aer_fit_metric_budget]: blueprint ce:fit.
    In the initial estimates for the projected data the
    slope can be bounded by one. These constants therefore
    precede the choice of its final bound. *)
Lemma aer_fit_metric_budget G :
  metric (T+2) slope G alpha ->
  S (top+2) f 1 /\ metric top slope G 1.
Proof.
move=> gf.
have [ap a1] := andP (aer_fit_slope_small small).
have le : top <= T+2 by rewrite lerD2l.
have [gc dc inv] := aer_fit_metric_lower le gf.
have bound : delta alpha <= delta 1.
  have low := ltW ap.
  apply: ler_wpM2l; first exact (ler0n R m).
  apply: ler_wpM2r; first exact (ler0n R 2).
  apply: ler_wpM2l; first exact (ler0n R l).
  exact (ler_pM low low a1 a1).
split; first by move=> i; exact (aer_fit_wiener_order (le_refl _) a1 (fc i)).
split=> // i j.
exact (aer_fit_wiener_order (le_refl _) bound (dc i j)).
Qed.

(** Source for [aer_fit_small_coefficients]: blueprint eq:ce:moment.
    At the smaller slope the metric and drift satisfy
    the thresholds for both linear inverses. *)
Lemma aer_fit_small_coefficients G :
  metric (T+2) slope G alpha ->
  [ /\ metric top slope G alpha,
    (forall i j, W (T+2) (D G i j) eps),
    (forall r h i, W T (Z G r h i) eps) &
    0 <= delta alpha <= limit ].
Proof.
move=> gf.
have le : top <= T+2 by rewrite lerD2l.
have le0 : T <= T+2 by rewrite lerDl.
have le1 : T+2 <= top+2 by rewrite lerD2r lerDl.
have fc0 r := aer_fit_wiener_order le1 (le_refl _) (fc r).
have bound := aer_fit_graph_flux_bound tp fc0 (aer_fit_metric_lower le0 gf).
have [_ dc _] := gf.
have lim := aer_fit_metric_small small.
rewrite le_min in lim.
have [ep lp] := andP lim.
have ap := ltW (andP (aer_fit_slope_small small)).1.
split.
- exact (aer_fit_metric_lower le gf).
- by move=> i j; exact (aer_fit_wiener_order (le_refl _) ep (dc i j)).
- by move=> r h i; exact (aer_fit_wiener_order (le_refl _) (aer_fit_drift_small small) (bound r h i)).
by rewrite lp andbT !mulr_ge0 ?ler0n.
Qed.
End FitSmallGraph.
