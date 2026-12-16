(** OpenAI (2026), Lemma 7.1. Interior replacement with a weak error estimate *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitResolvent FitSecondOrder FitNeumann FitEllipticGain FitPrincipal
  FitLevel FitRows FitBootstrap FitEllipticMap FitSystemInterior FitHomogeneous FitRepair
  FitAbsorb FitInnerEquation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitApproximation.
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

(** Source for [aer_fit_approximation]: blueprint eq:ce:inverse.
    The solution gains d orders on an interior cut-off. At
    the original order its distance to the data is bounded
    by the residual two orders lower. The same replacement
    works on every smaller cut-off. *)
Theorem aer_fit_approximation a g A M :
  0 <= A -> 0 <= M -> S s a A -> S (s-2) g M ->
  mul v b = zero -> (forall j, mul v (E a j) = mul v (g j)) ->
  exists u, [ /\ 0 <= cost.1, S (s+d0%:Z) u (cost.1*(A+2*(H*M))) &
    forall z Z, W auxiliary z Z -> mul z v = z ->
      S s (restrict z (sub a u)) (Z*(2*(H*M))) /\
      forall j, mul (sq (sq z)) (E u j) = zero ].
Proof.
move=> ap mp ac gc off residual.
have [s0 _ s2] := @aer_fit_start_margin s d0.
have [t0 _ t2] := @aer_fit_initial_coefficients s T bottom.
have lo (i : int) : `|i| <= `|i|+2 by rewrite lerDl.
have b2 := aer_fit_wiener_order (le_trans (ler_norm _) t2) (le_refl _) bb.
have c2 j r := aer_fit_wiener_order t2 (le_refl _) (smooth j r).
have v2 := aer_fit_wiener_order (le_trans (lo _) s2) (le_refl _) vc.
have a2 : S (s-2+2) a A by rewrite subrK.
have [f [fc err eqn]] := @aer_fit_repair R m J I source p q c b B eps
  unit small (s-2) c2 a g v A M K b2 v2 off mp a2 gc residual.
have f2 := fc.
rewrite subrK in fc err.
have hp : 0 <= H := addr_ge0
  (mulr_ge0 (sqr_ge0 _) (addr_ge0 ler01 (aer_fit_wiener_nonnegative bb))) ler01.
have bound := addr_ge0 ap (mulr_ge0 (ler0n R 2) (mulr_ge0 hp mp)).
have [pos high] := @aer_fit_homogeneous R m J I source p q c b B eps unit small
  s d0 T v K bottom top ep smooth bb vc f _ bound fc eqn.
exists (iter d0 cut f); split=> // z Z zc inside.
have z0 := aer_fit_wiener_order (le_trans (lo _) s0) (le_refl _) zc.
have v0 := aer_fit_wiener_order (le_trans (lo _) s0) (le_refl _) vc.
split.
- exact (@aer_fit_absorb_error R m s z Z z0 J d0 v a f K A _ _ v0 inside ac fc err).
have same : P = E.
  apply: funext=> u; apply: funext=> j; apply: funext=> k.
  exact (@aer_fit_principal_identity R m J I source p q c u j k).
have full := @aer_fit_principal_bound R m J I c `|s-2| eps ep c2.
have z2 := aer_fit_wiener_order s2 (le_refl _) zc.
have vfull := aer_fit_wiener_order s2 (le_refl _) vc.
have local0 j : mul v (P f j) = zero by rewrite same; apply: funext=> k; exact (eqn _ _).
rewrite -same.
exact (@aer_fit_inner_equation R m J labels alpha (beta p) (beta q) gamma
  (s-2) d0 z v f Z K _ _ z2 vfull f2 full inside local0).
Qed.
End FitApproximation.
