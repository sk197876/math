(** OpenAI (2026), Lemma 7.1. Locality of a second order equation on the period cube *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitResolvent FitSecondOrder FitNeumann FitEllipticGain FitPrincipal
  FitLevel FitRows FitBootstrap FitEllipticMap FitSystemInterior.
From OpenAI2026aer Require Import FitCharacter FitEvaluation FitValueSum FitLocality.
From Federer Require Import GrassmannAbbreviations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitEquationLocal.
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
Local Notation cst := (@aer_fit_constant R m).
Local Notation lap := (@aer_fit_laplacian R m).
Variables (J : Type) (I : finType).
Local Notation field := (J -> coeff).
Local Notation S := (@aer_fit_system R m J).
Variables (source : J -> I -> J) (p q : J -> I -> idx) (c : J -> I -> coeff).
Local Notation G := (@aer_fit_second_order R m J I source p q c).
Local Notation labels := ([the finType of ('I_m+I)%type]).
Local Notation alpha := (@aer_fit_principal_source m J I source).
Local Notation beta := (@aer_fit_principal_index m J I).
Local Notation gamma := (@aer_fit_principal_coefficient R m J I c).
Local Notation P := (@aer_fit_second_order R m J labels alpha (beta p) (beta q) gamma).
Local Notation E := (@aer_fit_elliptic R m J I source p q c).
Local Notation V := (@aer_fit_function R m).
Local Notation sq b := (mul b b).
Variables (t : int) (eps : R).
Hypothesis tp : 0 <= t.


(** Source for [aer_fit_fourth_value]: blueprint eq:ce:inverse.
    Four factors of the cut-off may occur after taking
    two derivatives. Their product vanishes only where
    the cut-off vanishes. *)
Lemma aer_fit_fourth_value z a Z A x :
  W t z Z -> W t a A -> mul (sq (sq z)) a = zero ->
  V z x != 0 -> V a x = 0.
Proof.
move=> zc ac nil nz.
have z2 := aer_fit_multiply_smooth tp zc zc.
have z4 := aer_fit_multiply_smooth tp z2 z2.
have eqn := congr1 (fun b => V b x) nil.
rewrite (aer_fit_value_multiply x tp z4 ac) (aer_fit_value_multiply x tp z2 z2)
  (aer_fit_value_multiply x tp zc zc) aer_fit_value_zero in eqn.
have on : (V z x*V z x)*(V z x*V z x) != 0 by rewrite !mulf_neq0.
exact (mulfI on (eq_trans eqn (esym (mulr0 _)))).
Qed.

(** Source for [aer_fit_cut_value]: blueprint eq:ce:inverse.
    On a nonzero level of the cut-off the absorbed
    multiplier is one. *)
Lemma aer_fit_cut_value z a Z A x :
  W t z Z -> W t a A -> mul z a = z ->
  V z x != 0 -> V a x = 1.
Proof.
move=> zc ac same nz.
have eqn := congr1 (fun b => V b x) same.
rewrite (aer_fit_value_multiply x tp zc ac) in eqn.
exact (mulfI nz (eq_trans eqn (esym (mulr1 _)))).
Qed.

(** Source for [aer_fit_equation_local]: blueprint eq:ce:inverse.
    To replace a smooth field in the local equation,
    apply the second order operator to the difference.
    The principal term is included among its rows. *)
Theorem aer_fit_equation_local z (a b : field) Z A B :
  0 <= eps -> (forall j r, W t (c j r) eps) ->
  W (t+2) z Z -> S (t+2) a A -> S (t+2) b B ->
  (forall j, mul z (a j) = mul z (b j)) ->
  forall j x, V z x != 0 -> V (E a j) x = V (E b j) x.
Proof.
move=> ep smooth zc ac bc local j x nz.
have full := @aer_fit_principal_bound R m J I c t eps ep smooth.
have z0 : W (`|t|+2) z Z by rewrite ger0_norm.
have exact0 h r : W `|t| (gamma h r) (1+eps) by rewrite ger0_norm //; exact (full h r).
have top : 0 <= t+2 := addr_ge0 tp (ler0n _ 2).
have z1 : W `|t+2| z Z by rewrite ger0_norm.
pose diff h k := a h k-b h k.
have dc h := aer_fit_wiener_subtract (ac h) (bc h).
have nil h : mul z (diff h) = zero.
  rewrite /diff (aer_fit_multiply_subtract z1 (ac h) (bc h)) local.
  by apply: funext=> k; rewrite subrr.
have vanish := @aer_fit_system_local R m J labels alpha (beta p) (beta q) gamma
  t z diff Z _ _ z0 dc exact0 nil j.
have norm0 := @aer_fit_second_bound R m J labels alpha (beta p) (beta q) gamma
  t _ exact0.
have law := @aer_fit_second_subtract R m J labels alpha (beta p) (beta q) gamma
  t _ exact0 a b _ _ ac bc.
have low : t <= t+2 by rewrite lerDl.
have small := aer_fit_wiener_order low (le_refl _) zc.
have value := aer_fit_fourth_value small (norm0 diff _ dc j) vanish nz.
have same : P = E.
  apply: funext=> f; apply: funext=> h; apply: funext=> k.
  exact (@aer_fit_principal_identity R m J I source p q c f h k).
rewrite /diff law (aer_fit_value_subtract x tp (norm0 a _ ac j) (norm0 b _ bc j)) in value.
by rewrite -same; apply/eqP; rewrite -subr_eq0 value.
Qed.
End FitEquationLocal.
