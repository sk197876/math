(** OpenAI (2026), Lemma 7.1. Interior estimates for the difference of two fits *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitResolvent FitSecondOrder FitNeumann FitEllipticGain FitPrincipal
  FitLevel FitRows FitBootstrap FitEllipticMap FitSystemInterior FitHomogeneous FitRepair
  FitAbsorb FitInnerEquation FitApproximation FitImprove.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitOverlapGain.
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
Local Notation budget := (@aer_fit_interior_budget R m I B eps (K*K*(K*K))).
Local Notation cost := (@aer_fit_interior_cost R budget d0).

Local Notation fourth z := (sq (sq z)).


(** Source for [aer_fit_overlap_gain]: blueprint eq:ce:overlap.
    The input estimate is on the outer cut-off only. The
    estimate in the stronger norm holds for a representative
    on each smaller cut-off simultaneously. *)
Theorem aer_fit_overlap_gain (a : field) z A Z M :
  W auxiliary z Z -> S s a A -> 0 <= M -> S s (restrict z a) M ->
  mul v z = v -> (forall j, mul z (E a j) = zero) ->
  exists f, [ /\ 0 <= cost.1, S (s+d0%:Z) f (cost.1*M) &
    forall w D, W auxiliary w D -> mul w (fourth v) = w ->
      mul w z = w -> restrict w f = restrict w a ].
Proof.
move=> zc ac mp close inside eqn.
have [s0 _ s2] := @aer_fit_start_margin s d0.
have [_ _ t2] := @aer_fit_initial_coefficients s T bottom.
have lo : `|s| <= `|s|+2 by rewrite lerDl.
have pos := le_trans (normr_ge0 _) (le_trans lo s0).
have v2 := aer_fit_wiener_order s2 (le_refl _) vc.
have z2 := aer_fit_wiener_order s2 (le_refl _) zc.
have a2 : S (s-2+2) a A by rewrite subrK.
have c2 j r := aer_fit_wiener_order t2 (le_refl _) (smooth j r).
have full := @aer_fit_principal_bound R m J I c `|s-2| eps ep c2.
have same : P = E.
  apply: funext=> f; apply: funext=> j; apply: funext=> k.
  exact (@aer_fit_principal_identity R m J I source p q c f j k).
have local0 j : mul z (P a j) = zero by rewrite same.
have local1 := @aer_fit_inner_equation R m J labels alpha (beta p) (beta q) gamma
  (s-2) 1%N v z a K Z A _ v2 z2 a2 full inside local0.
rewrite same in local1.
have square := aer_fit_multiply_smooth pos vc vc.
have v4 := aer_fit_multiply_smooth pos square square.
have [f [bound fc hit]] := @aer_fit_compare R m J I source p q c b B eps
  unit small s d0 T (fourth v) _ bottom top ep smooth bb v4
  (restrict z a) M mp close local1.
exists f; split=> // w D wc on absorbed.
rewrite (hit w D wc on).
have w0 := aer_fit_wiener_order (le_trans lo s0) (le_refl _) wc.
have z0 := aer_fit_wiener_order (le_trans lo s0) (le_refl _) zc.
by apply: funext=> j; exact (aer_fit_absorb w0 z0 absorbed (ac j)).
Qed.
End FitOverlapGain.
