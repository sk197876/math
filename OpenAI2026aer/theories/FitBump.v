(** OpenAI (2026), Lemma 7.1. Restoring the zero Fourier coefficient away from the working ball *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter FitEvaluation
  FitConjugate FitBall FitIdentity FitStar FitMonomial FitResolvent FitPhase.
From Federer Require Import GrassmannAbbreviations CircularTrigonometryUP
  CircularTrigonometrySealed EuclideanCoordinateMetric EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormInequalities MetricClosedBalls FiniteSeparatedMetricNetUP
  EuclideanClosedBallCompact UniformEllipticCoefficients.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitBump.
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
Local Notation cube := (@aer_fit_cube R m).
Local Notation star := (@aer_fit_conjugate R m).
Local Notation zero := (fun _ : L => (0:C)).
Local Notation pi := (@CircularTrigonometry.half_period R).
Variable d : nat.
Local Notation t := d%:Z.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation sizeE := (inner_norm (@euclidean_inner_productP R m)).
Local Notation closed := (@metric_closed_ball R X).
Local Notation unit := (@aer_fit_constant R m 1).


(** Source for [aer_fit_bump]: blueprint eq:ce:inverse.
    A cut-off a equals one on the working ball. For a translate
    a' vanishing there, the function 1-a+a' vanishes there
    and has mean one. This construction needs no integration
    on a multidimensional torus. *)
Theorem aer_fit_bump s :
  (0 < m)%N -> 0 < s -> 4*s < pi ->
  exists b B, [ /\ W t b B, star b = b, b 0 = 1 &
    forall x, sizeE x <= s -> V b x = 0 ].
Proof.
move=> mp sp room.
have tp : (0:int) <= t by [].
have [a [A [ac real plateau support]]] := @aer_fit_ball_cutoff R m d s (2*s)
  (ltW sp) (ltac:(by lra)) (ltac:(by lra)).
pose y : E := [ffun _ => 3*s].
pose b : coeff := fun k => unit k-a k+a k*P k y.
have uc := @aer_fit_constant_bound R m 1 t.
have tc := aer_fit_translate_bound y ac.
have bc := aer_fit_wiener_add (aer_fit_wiener_subtract uc ac) tc.
have formula x : V b x = 1-V a x+V a (y+x).
  by rewrite /b (aer_fit_value_add x tp (aer_fit_wiener_subtract uc ac) tc)
    (aer_fit_value_subtract x tp uc ac) (aer_fit_value_translate y x tp ac)
    aer_fit_value_constant.
exists b,(N 1+A+A); split=> //.
- apply: (proj2 (aer_fit_real_identity tp bc))=> x _.
  have one : conjugate (1:C) = 1 by rewrite -[1](@rmorph1 _ _ emb) conjugate_real.
  have ident z : conjugate (V a z) = V a z
    by rewrite -(aer_fit_conjugate_value z tp ac) real.
  by rewrite formula !conjugate_add aer_fit_conjugate_negative one !ident.
- have same : P 0 y = 1.
    rewrite /P big1 ?aer_fit_phase_zero //.
    by move=> i _; rewrite ffunE rmorph0 mul0r.
  by rewrite /b /unit eqxx same mulr1 subrK.
move=> x sx.
have close i := le_trans (@euclidean_coordinate_norm_bound R m i x) sx.
have cy : cube (y+x).
  move=> i; rewrite /y !ffunE.
  apply: le_lt_trans (ler_normD _ _) _.
  rewrite (gtr0_norm (ltac:(by rewrite mulr_gt0) : 0 < 3*s)).
  by have := close i; lra.
rewrite formula (plateau x sx) subrr add0r.
apply/eqP; apply/negPn; apply/negP=> nz.
have bad := support _ cy nz.
pose i := Ordinal mp.
have short := le_lt_trans (@euclidean_coordinate_norm_bound R m i (y+x)) bad.
rewrite /y !ffunE in short.
have low := ler_norm (3*s+x i).
have tail := ler_norm (-x i).
rewrite normrN in tail.
by have := close i; lra.
Qed.
End FitBump.
