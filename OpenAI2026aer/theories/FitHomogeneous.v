(** OpenAI (2026), Lemma 7.1. The interior estimate at all prescribed integral orders *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitResolvent FitSecondOrder FitNeumann FitEllipticGain FitPrincipal
  FitLevel FitRows FitBootstrap FitEllipticMap FitSystemInterior.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitHomogeneous.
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

(** Source for [aer_fit_interior_budget]: blueprint eq:ce:inverse.
    Use a common upper bound for the cut-off, the commutators
    and a single gain on the torus. *)
Definition aer_fit_interior_budget :=
  K+rows*(3*K)+rows*(2*K*K)+2*H*(1+B).
Local Notation budget := aer_fit_interior_budget.
Local Notation cost := (@aer_fit_interior_cost R budget d0).

(** Source for [aer_fit_homogeneous]: blueprint eq:ce:inverse.
    Start at an arbitrary signed order s. If the cut-off kills
    the residual, multiplication by its d-th power improves
    regularity by d orders. The coefficient threshold and the
    final constant are independent of the particular solution. The required coefficient
    order is only the larger of the initial absolute order
    plus two and the final order minus two. *)
Theorem aer_fit_homogeneous a M :
  0 <= M -> S s a M -> (forall j k, cut (E a) j k = 0) ->
  0 <= cost.1 /\ S (s+d0%:Z) (iter d0 cut a) (cost.1*M).
Proof.
move=> mp ac localized.
have kp := aer_fit_wiener_nonnegative vc.
have bp := aer_fit_wiener_nonnegative bb.
have hp : 0 <= H := addr_ge0 (mulr_ge0 (sqr_ge0 _) (addr_ge0 ler01 bp)) ler01.
have rp : 0 <= rows := mulr_ge0 (ler0n R _) (addr_ge0 ler01 ep).
have one := mulr_ge0 rp (mulr_ge0 (ler0n R 3) kp).
have two := mulr_ge0 rp (mulr_ge0 (mulr_ge0 (ler0n R 2) kp) kp).
have inv := mulr_ge0 (mulr_ge0 (ler0n R 2) hp) (addr_ge0 ler01 bp).
have cp : 0 <= budget := addr_ge0 (addr_ge0 (addr_ge0 kp one) two) inv.
have ck : K <= budget by rewrite /budget; lra.
have first : rows*(3*K) <= budget by rewrite /budget; lra.
have second : rows*(2*K*K) <= budget by rewrite /budget; lra.
have third : 2*H*(1+B) <= budget by rewrite /budget; lra.
have same : P = E.
  apply: funext=> u; apply: funext=> j; apply: funext=> k.
  exact (@aer_fit_principal_identity R m J I source p q c u j k).
have full := @aer_fit_principal_bound R m J I c T eps ep smooth.
rewrite -same in localized.
apply: (@aer_fit_system_interior R m J labels alpha (beta p) (beta q) gamma v
  s d0 T (1+eps) K bottom full vc budget top cp ck first second _ a M mp ac localized).
move=> n nd f A D ap dp fc equation.
rewrite same in equation.
pose t := s+n%:Z.
have [w1 w2] := @aer_fit_level_gain s d0 T bottom top n nd.
have c1 j r := aer_fit_wiener_order w1 (le_refl _) (smooth j r).
have c2 j r := aer_fit_wiener_order w2 (le_refl _) (smooth j r).
have b1 := aer_fit_wiener_order (le_trans (ler_norm _) w1) (le_refl _) bb.
have gain := @aer_fit_one_gain R m J I source p q c b B eps unit small
  t f A D b1 c2 c1 ap dp fc equation.
have enlarged : D+A*B <= (1+B)*(A+D).
  have pos := mulr_ge0 bp dp.
  by rewrite mulrDl mul1r mulrDr [B*A]mulrC; lra.
have cap : 2*(H*(D+A*B)) <= budget*(A+D).
  rewrite mulrA.
  apply: le_trans (ler_wpM2l (mulr_ge0 (ler0n R 2) hp) enlarged) _.
  rewrite mulrA; exact (ler_wpM2r (addr_ge0 ap dp) third).
by move=> j; exact (aer_fit_wiener_order (le_refl _) cap (gain j)).
Qed.
End FitHomogeneous.
