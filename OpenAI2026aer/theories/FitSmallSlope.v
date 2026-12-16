(** OpenAI (2026), Lemma 7.1. Choice of a common bound for the slopes *)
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
  FitLinearResidual.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitSmallSlope.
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
Variable B0 : R.
Local Notation H0 := ((1+m%:R)^+2*(1+B0)+1).


(** Source for [aer_fit_pair_small]: blueprint eq:ce:inverse.
    The scalar and vector equations use one smallness
    threshold for the coefficients of the perturbation. *)
Lemma aer_fit_pair_small :
  exists eps, [ /\ 0 < eps, H0*(#|single|%:R*(2*eps)) <= 1/2 &
    H0*(#|labels|%:R*(2*eps)) <= 1/2 ].
Proof.
have half : 0 < (1:R)/2 by rewrite divr_gt0.
have [r [rp ra]] := aer_fit_small_factor (H0*(#|single|%:R*2)) half.
have [s [sp sa]] := aer_fit_small_factor (H0*(#|labels|%:R*2)) half.
pose eps := Num.min r s.
have ep : 0 < eps by rewrite /eps lt_min rp sp.
exists eps; split=> //.
- rewrite (mulrA _ 2 eps) (mulrA H0 _ eps); apply: ra; by rewrite (ltW ep) /eps ge_min lexx.
rewrite (mulrA _ 2 eps) (mulrA H0 _ eps); apply: sa; by rewrite (ltW ep) /eps ge_min lexx orbT.
Qed.

(** Source for [aer_fit_small_square]: blueprint eq:ce:inverse.
    All coefficient bounds involve the square of the
    slope. *)
Lemma aer_fit_small_square (P Q : R) :
  0 < Q -> exists r, 0 < r /\ forall x, 0 <= x <= 1 -> x <= r -> P*x^+2 <= Q.
Proof.
move=> qp.
have [r [rp bound]] := aer_fit_small_factor P qp.
exists r; split=> // x /andP[xp x1] xr.
apply: bound; apply/andP; split; first exact (sqr_ge0 x).
rewrite expr2; apply: le_trans (ler_wpM2l xp x1) _; by rewrite mulr1.
Qed.

(** Source for [aer_fit_small_slope]: blueprint eq:ce:inverse.
    The mass estimate supplies the threshold for the
    gradient. It is fixed before the choice of slope. *)
Theorem aer_fit_small_slope (eps limit : R) :
  0 < eps -> 0 < limit ->
  exists a, [ /\ 0 < a <= 1, M*(L0*(a*a)) <= 1/2,
    delta a <= Num.min eps limit, size a+size a <= eps &
    H0*(#|labels0|%:R*K a) <= 1/2 ].
Proof.
move=> ep lp.
have half : 0 < (1:R)/2 by rewrite divr_gt0.
have mp : 0 < Num.min eps limit by rewrite lt_min ep lp.
have [r [rp r0]] := aer_fit_small_square (M*L0) half.
have [s [sp s0]] := aer_fit_small_square (M*(L0*2)) mp.
have [t [tp t0]] := aer_fit_small_square (4*M^+2) ep.
have [u [up u0]] := aer_fit_small_square
  (H0*(#|labels0|%:R*(M*(L0*2)+8*M^+3))) half.
pose a := Num.min 1 (Num.min r (Num.min s (Num.min t u))).
have ap : 0 < a by rewrite /a !lt_min ltr01 rp sp tp up.
have a1 : a <= 1 by rewrite /a ge_min lexx.
have good : 0 <= a <= 1 by rewrite (ltW ap) a1.
have ar : a <= r by rewrite /a !ge_min lexx !orbT.
have aS : a <= s by rewrite /a !ge_min lexx !orbT.
have at0 : a <= t by rewrite /a !ge_min lexx !orbT.
have au : a <= u by rewrite /a !ge_min lexx !orbT.
exists a; split; first by rewrite ap a1.
- by rewrite (mulrA M L0) -expr2; exact (r0 a good ar).
- have eqn : delta a = M*(L0*2)*a^+2 by ring.
  by rewrite eqn; exact (s0 a good aS).
- have eqn : size a+size a = 4*M^+2*a^+2 by ring.
  by rewrite eqn; exact (t0 a good at0).
have eqn : H0*(#|labels0|%:R*K a) =
    H0*(#|labels0|%:R*(M*(L0*2)+8*M^+3))*a^+2 by rewrite /K; ring.
by rewrite eqn; exact (u0 a good au).
Qed.
End FitSmallSlope.
