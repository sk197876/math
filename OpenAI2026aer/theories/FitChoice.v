(** OpenAI (2026), Lemma 7.1. Order of choice of the constants in the inverse *)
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
  FitLinearResidual FitSmallSlope.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitChoice.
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


(** Source for [aer_fit_parameters]: blueprint eq:ce:inverse.
    The two elliptic estimates use the same coefficient
    bound. The threshold for the reciprocal of the density
    is imposed on the graph after solving the two linear
    equations. *)
Record aer_fit_parameters (eps limit alpha : R) : Prop := {
  aer_fit_coefficient_positive : 0 < eps;
  aer_fit_density_small : H0*(#|single|%:R*(2*eps)) <= 1/2;
  aer_fit_moment_small : H0*(#|labels|%:R*(2*eps)) <= 1/2;
  aer_fit_threshold_positive : 0 < limit;
  aer_fit_mass_anchor : anchor eps limit;
  aer_fit_slope_small : 0 < alpha <= 1;
  aer_fit_inverse_small : M*(L0*(alpha*alpha)) <= 1/2;
  aer_fit_metric_small : delta alpha <= Num.min eps limit;
  aer_fit_drift_small : size alpha + size alpha <= eps;
  aer_fit_secant_small : H0*(#|labels0|%:R*K alpha) <= 1/2
}.

(** Source for [aer_fit_choose_parameters]: blueprint eq:ce:inverse.
    The constants depend only on the two dimensions,
    the orders of the estimates, the cutoffs, the bound
    for the projected data and the lower mass bound. *)
Theorem aer_fit_choose_parameters :
  `|s|+2 <= T -> 0 < B -> 0 < inner ->
  exists eps limit alpha, aer_fit_parameters eps limit alpha.
Proof.
move=> bottom bp lp.
have [eps [ep small1 small]] := @aer_fit_pair_small R m l B.
have low : `|s| <= T.
  apply: le_trans _ bottom; by rewrite lerDl.
have pos : 1 <= T+1 by rewrite lerDr; exact (le_trans (normr_ge0 _) low).
have hi : `|s| <= T+1 by apply: le_trans low _; rewrite lerDl.
have sp : s <= 0 by rewrite oppr_le0.
have [limit [limp choice]] := @aer_fit_pair_anchor_small R m s (T+1)
  (sizes eps).1.1 B inner (loss eps) (gradient eps) sp pos hi bp lp.
have [alpha [ap inv db zb secant]] := @aer_fit_small_slope R m l B eps limit ep limp.
by exists eps, limit, alpha; constructor.
Qed.
End FitChoice.
