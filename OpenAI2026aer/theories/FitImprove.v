(** OpenAI (2026), Lemma 7.1. Improving a weak residual on a smaller patch *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitResolvent FitSecondOrder FitNeumann FitEllipticGain FitPrincipal
  FitLevel FitRows FitBootstrap FitEllipticMap FitSystemInterior FitHomogeneous FitRepair
  FitAbsorb FitInnerEquation FitApproximation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitImprove.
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
Variables (b : coeff) (B eps : R).
Local Notation H := ((1+m%:R)^+2*(1+B)+1).
Local Notation price := (#|I|%:R*eps).
Hypotheses (unit : b 0 = 1) (small : H*price <= 1/2).
Local Notation labels := ([the finType of ('I_m+I)%type]).
Local Notation alpha := (@aer_fit_principal_source m J I source).
Local Notation beta := (@aer_fit_principal_index m J I).
Local Notation gamma := (@aer_fit_principal_coefficient R m J I c).
Local Notation P := (@aer_fit_second_order R m J labels alpha (beta p) (beta q) gamma).
Local Notation E := (@aer_fit_elliptic R m J I source p q c).
Variables (s : int) (d0 : nat) (T : int) (v : coeff) (K : R).
Local Notation auxiliary := (`|s|+d0%:Z+4).
Local Notation cut := (@aer_fit_cut_system R m J v).
Local Notation rows := (#|labels|%:R*(1+eps)).
Hypotheses (bottom : `|s|+2 <= T) (top : s+d0%:Z-2 <= T)
  (ep : 0 <= eps) (smooth : forall j r, W T (c j r) eps)
  (bb : W T b B) (vc : W auxiliary v K).
Local Notation restrict := (@aer_fit_cut_system R m J).
Local Notation sub a f := (fun j k => a j k-f j k).
Local Notation sq z := (mul z z).
Local Notation budget := (@aer_fit_interior_budget R m I B eps K).
Local Notation cost := (@aer_fit_interior_cost R budget d0).


(** Source for [aer_fit_improve]: blueprint eq:ce:inverse.
    Use the localisation of the residual itself as a global
    right side. The two cut-offs leave room for the interior
    estimate and the final homogeneous equation. *)
Theorem aer_fit_improve a z A M Z :
  0 <= A -> 0 <= M -> S s a A -> W `|s-2| z Z ->
  mul v b = zero -> mul v z = v ->
  S (s-2) (restrict z (E a)) M ->
  exists u, [ /\ 0 <= cost.1, S (s+d0%:Z) u (cost.1*(A+2*(H*M))) &
    forall w D, W auxiliary w D -> mul w v = w ->
      S s (restrict w (sub a u)) (D*(2*(H*M))) /\
      forall j, mul (sq (sq w)) (E u j) = zero ].
Proof.
move=> ap mp ac zc off inside error.
have [_ _ s2] := @aer_fit_start_margin s d0.
have [_ _ t2] := @aer_fit_initial_coefficients s T bottom.
have c2 j r := aer_fit_wiener_order t2 (le_refl _) (smooth j r).
have lo : `|s-2| <= `|s-2|+2 by rewrite lerDl.
have v2 := aer_fit_wiener_order (le_trans lo s2) (le_refl _) vc.
have a2 : S (s-2+2) a A by rewrite subrK.
have bound := @aer_fit_operator_bound R m J I source p q c eps (s-2) c2 a A a2.
apply: (@aer_fit_approximation R m J I source p q c b B eps unit small s d0 T v K
  bottom top ep smooth bb vc a (restrict z (E a)) A M ap mp ac error off).
move=> j; exact (esym (aer_fit_absorb v2 zc inside (bound j))).
Qed.

(** Source for [aer_fit_compare]: blueprint eq:ce:fit.
    For the overlap estimate apply the same regularity gain
    to a localised solution exactly. The negative norm enters
    linearly and there is no contribution from a right side. *)
Theorem aer_fit_compare a A :
  0 <= A -> S s a A -> (forall j, mul v (E a j) = zero) ->
  exists u, [ /\ 0 <= cost.1, S (s+d0%:Z) u (cost.1*A) &
    forall z Z, W auxiliary z Z -> mul z v = z ->
      restrict z u = restrict z a ].
Proof.
move=> ap ac vanish.
have eqn j k : mul v (E a j) k = 0 by rewrite vanish.
have [pos high] := @aer_fit_homogeneous R m J I source p q c b B eps unit small
  s d0 T v K bottom top ep smooth bb vc a A ap ac eqn.
exists (iter d0 cut a); split=> // z Z zc inside.
have [s0 _ _] := @aer_fit_start_margin s d0.
have lo : `|s| <= `|s|+2 by rewrite lerDl.
have z0 := aer_fit_wiener_order (le_trans lo s0) (le_refl _) zc.
have v0 := aer_fit_wiener_order (le_trans lo s0) (le_refl _) vc.
exact (aer_fit_absorb_powers z0 d0 v0 inside ac).2.
Qed.
End FitImprove.
