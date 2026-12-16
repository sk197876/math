(** OpenAI (2026), Lemma 7.1. The weak error after division by the smooth density *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitCharacter
  FitEvaluation FitValueSum FitLaplacian FitLeibniz FitAlgebraLaws FitAssociative FitProductValues FitMomentOperator FitFluxValues FitDensityRule
  FitIteration FitResolvent FitJacobi FitJacobiValue FitJacobiProduct FitFluxPair FitRecovery.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitFluxRemainder.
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
Local Notation d := (@aer_fit_differentiate R m).
Local Notation base := ('I_m -> 'I_m -> coeff).
Local Notation M := (m%:R:R).
Variable t : int.
Hypothesis tp : 0 <= t.
Variable G : base.
Local Notation flux := (@aer_fit_moment_flux R m G).
Variable B : R.
Hypothesis gb : forall i j, W (t+2) (G i j) B.
Local Notation d0 u i j := (d j (mul (G i j) u)).
Local Notation e0 u i j := (d i (d0 u i j)).
Hypothesis symmetric : forall i j, G i j = G j i.
Variable J : finType.
Local Notation field := (J -> coeff).
Local Notation S := (@aer_fit_system R m J).
Local Notation Y := (#|J|%:R:R).
Local Notation sub a b := (fun k => a k-b k).
Local Notation cst := (@aer_fit_constant R m).
Local Notation D := (fun i j => sub (G i j) (cst (i == j)%:R)).
Local Notation L0 := (@aer_fit_density_laplacian R m G).
Variable Z : J -> J -> 'I_m -> coeff.
Local Notation P0 := (@aer_fit_jacobi R m J G D Z).
Variables H K : R.
Hypotheses (db : forall i j, W (t+2) (D i j) H)
  (zb : forall r h i, W t (Z r h i) K).
Local Notation cost A := (M*(M*(B*A))+Y*(M*(K*(M*(B*A))))).
Local Notation drift a r h i := (mul (Z r h i) (flux (a h) i)).
Local Notation times a b := (fun j => mul a (b j)).

Local Notation cube := (@aer_fit_cube R m).
Local Notation term := (@aer_fit_displacement_value R m G J Z).
Local Notation pair := (@aer_fit_flux_pair R m J Z).
Variables (a z e : coeff) (b : field) (A D0 Z0 D1 : R).
Hypotheses (ac : W (t+2) a A) (bc : S (t+2) b D0) (zc : W t z Z0)
  (ec : W t e D1).
Local Notation f := (fun i => mul z (flux a i)).
Local Notation bill := (D0+D0+Y*(K*D0)).


(** Source for [aer_fit_mixed_value]: blueprint ce:fit.
    Place the cut-off on the flux in the remainder of the
    product rule. *)
Lemma aer_fit_mixed_value r x :
  V (L0 a) x = 0 ->
  V (pair b f r) x =
    V z x*@aer_fit_density_remainder R m G J Z a b r x.
Proof.
move=> density.
have low : t <= t+1 by rewrite lerDl ler01.
have low1 : t+1 <= t+2 by rewrite lerD2l.
have bf j := aer_fit_wiener_order low1 (le_refl _) (bc j).
have flow i := aer_fit_wiener_order low (le_refl _) (aer_fit_flux_bound tp gb i ac).
have full i := aer_fit_multiply_smooth tp zc (flow i).
rewrite (@aer_fit_flux_pair_value R m J Z b t D0 K tp bf zb f _ r x full)
  /aer_fit_density_remainder density mul0r add0r mulrDr.
congr (_+_).
- rewrite [in RHS]mulrCA; congr (_*_).
  rewrite [in RHS]mulr_sumr; apply: eq_bigr=> i _.
  by rewrite (aer_fit_value_multiply x tp zc (flow i)) mulrA.
rewrite [in RHS]mulr_sumr; apply: eq_bigr=> h _.
rewrite [in RHS]mulr_sumr; apply: eq_bigr=> i _.
by rewrite (aer_fit_value_multiply x tp zc (flow i)); ring.
Qed.

(** Source for [aer_fit_local_flux_value]: blueprint ce:fit.
    Outside the cut-off the whole pairing vanishes.
    This conclusion requires no equation there. *)
Lemma aer_fit_local_flux_value r x :
  V z x = 0 -> V (pair b f r) x = 0.
Proof.
move=> off.
have low : t <= t+1 by rewrite lerDl ler01.
have low1 : t+1 <= t+2 by rewrite lerD2l.
have bf j := aer_fit_wiener_order low1 (le_refl _) (bc j).
have flow i := aer_fit_wiener_order low (le_refl _) (aer_fit_flux_bound tp gb i ac).
have full i := aer_fit_multiply_smooth tp zc (flow i).
rewrite (@aer_fit_flux_pair_value R m J Z b t D0 K tp bf zb f _ r x full).
have vanish i : V (f i) x = 0 by rewrite (aer_fit_value_multiply x tp zc (flow i)) off mul0r.
rewrite [\sum_(i<m) _]big1; last by move=> i _; rewrite vanish mul0r.
rewrite mulr0 add0r; apply: big1=> h _.
by apply: big1=> i _; rewrite vanish mul0r mulr0.
Qed.

(** Source for [aer_fit_flux_remainder]: blueprint ce:fit.
    Use the two homogeneous equations only where the
    multiplier is non-zero. The cost is proportional to the
    norm of the localised density flux. *)
Theorem aer_fit_flux_remainder s (q : field) Q0 U :
  `|s| <= t -> S t q Q0 ->
  (forall r x, cube x -> V (q r) x = term b r x) ->
  (forall x, cube x -> V z x != 0 ->
    [ /\ V e x*V a x = 1, V (L0 a) x = 0 &
      forall r, V (P0 (times a b) r) x = 0 ]) ->
  (forall i, W s (f i) U) ->
  S s (times z q) (D1*(M*(bill*U))).
Proof.
move=> le qc values equations weak r.
have low : t <= t+1 by rewrite lerDl ler01.
have low1 : t+1 <= t+2 by rewrite lerD2l.
have bf j := aer_fit_wiener_order low1 (le_refl _) (bc j).
have flow i := aer_fit_wiener_order low (le_refl _) (aer_fit_flux_bound tp gb i ac).
have full i := aer_fit_multiply_smooth tp zc (flow i).
have bounds := @aer_fit_flux_pair_bound R m J Z b t D0 K tp bf zb.
have tnorm : `|t| <= t by rewrite ger0_norm.
have strong := aer_fit_multiply_smooth tp ec (bounds t f _ tnorm full r).
have small := aer_fit_multiply_bound (aer_fit_wiener_order le (le_refl _) ec)
  (bounds s f U le weak r).
have identity : times z q r = (fun k => -mul e (pair b f r) k).
  apply: funext=> k; apply/eqP; rewrite -subr_eq0 opprK; apply/eqP.
  apply: (aer_fit_recovery tp (aer_fit_wiener_add (aer_fit_multiply_smooth tp zc (qc r)) strong)).
  move=> x cx; rewrite (aer_fit_value_add x tp (aer_fit_multiply_smooth tp zc (qc r)) strong)
    (aer_fit_value_multiply x tp zc (qc r))
    (aer_fit_value_multiply x tp ec (bounds t f _ tnorm full r)).
  case: (eqVneq (V z x) 0)=> [off|on].
  - by rewrite off (aer_fit_local_flux_value r off) mul0r mulr0 addr0.
  have [inverse zero eqn] := equations x cx on.
  have divide := eqn r.
  rewrite (@aer_fit_jacobi_product R m t tp G B gb symmetric J Z H K db zb a b A D0 r x ac bc)
    in divide.
  rewrite (values r x cx) (aer_fit_mixed_value r zero).
  have result : V z x*V e x*(V a x*term b r x+
        @aer_fit_density_remainder R m G J Z a b r x) = 0 by rewrite divide mulr0.
  rewrite mulrDr !mulrA -[V z x*V e x*V a x]mulrA inverse mulr1 in result.
  by rewrite !mulrA [V e x*V z x]mulrC.
rewrite identity; exact (aer_fit_wiener_negate small).
Qed.
End FitFluxRemainder.
