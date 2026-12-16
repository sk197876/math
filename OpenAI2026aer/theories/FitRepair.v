(** OpenAI (2026), Lemma 7.1. Removing a small local residual at a negative order *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets functions reals topology ring lra.
From Federer Require Import RealNormUP NormMetric CompleteMetricUP.
From Federer Require Import ScalarRestriction ComplexScalarUP ComplexScalarSealed
  ComplexScalarLaws ComplexModulus ComplexScalarNorm ComplexScalarNormCompleteness.
From OpenAI2026aer Require Import FitWeight FitWiener FitSumUP FitSumExistence FitSum FitSumLinearity
  FitSumReindex FitSumWeighted FitConvolution FitAlgebra FitLaplacian FitAlgebraLaws FitIteration
  FitResolvent FitSecondOrder FitNeumann FitEllipticGain FitPrincipal FitEllipticMap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory ComplexScalarTheory.
Local Open Scope classical_set_scope.
Local Open Scope fset_scope.
Local Open Scope ring_scope.

Section FitRepair.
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
Local Notation P := (@aer_fit_elliptic R m J I source p q c).
Local Notation sub a f := (fun j k => a j k-f j k).
Variable t : int.
Hypothesis cc : forall j r, W `|t| (c j r) eps.

(** Source for [aer_fit_operator_bound]: blueprint eq:ce:inverse.
    The Laplacian and the coefficient perturbation each lose
    at most two orders. *)
Lemma aer_fit_operator_bound a A :
  S (t+2) a A -> S t (P a) (m%:R*A+price*A).
Proof.
move=> ac j.
have each i : W t (d i (d i (a j))) A.
  exact (@aer_fit_partial_pair R m t (Some i) (Some i) _ _ (ac j)).
have diag := @aer_fit_wiener_uniform_sum R m [the finType of 'I_m] t
  (fun i => d i (d i (a j))) A each.
rewrite card_ord in diag.
have other := @aer_fit_second_bound R m J I source p q c t eps cc _ _ ac j.
exact (aer_fit_wiener_add diag other).
Qed.

(** Source for [aer_fit_operator_subtract]: blueprint eq:ce:inverse.
    The operator acts linearly on all distributions in its domain. *)
Lemma aer_fit_operator_subtract a f A D :
  S (t+2) a A -> S (t+2) f D ->
  P (sub a f) = sub (P a) (P f).
Proof.
move=> ac fc.
have same := @aer_fit_second_subtract R m J I source p q c t eps cc _ _ _ _ ac fc.
apply: funext=> j; apply: funext=> k.
by rewrite /P same !aer_fit_laplacian_multiplier; ring.
Qed.

(** Source for [aer_fit_repair]: blueprint eq:ce:inverse.
    The right side g extends the residual on the support of
    the interior cut-off. The bump is disjoint from that support.
    Subtract the torus solution to make the local equation exact. *)
Theorem aer_fit_repair a g v A M K :
  W t b B -> W `|t| v K -> mul v b = zero ->
  0 <= M -> S (t+2) a A -> S t g M ->
  (forall j, mul v (P a j) = mul v (g j)) ->
  exists f, [ /\ S (t+2) f (A+2*(H*M)),
    S (t+2) (sub a f) (2*(H*M)) &
    forall j k, mul v (P f j) k = 0 ].
Proof.
move=> bb vc off mp ac gc local0.
have [r [rc solve]] := @aer_fit_elliptic_on_torus R m J I source p q c b B eps
  unit small t g M bb cc mp gc.
exists (sub a r); split.
- by move=> j; exact (aer_fit_wiener_subtract (ac j) (rc j)).
- move=> j.
  have id : (fun k => a j k-(a j k-r j k)) = r j
    by apply: funext=> k; rewrite opprB addrCA subrr addr0.
  by rewrite id; exact (rc j).
move=> j k.
have ra := aer_fit_operator_bound ac j.
have rr := aer_fit_operator_bound rc j.
have eqn : P r j = (fun z => g j z-r j 0*b z)
  by apply: funext=> z; exact (solve _ _).
rewrite (aer_fit_operator_subtract ac rc) (aer_fit_multiply_subtract vc ra rr)
  (local0 j) eqn (aer_fit_multiply_subtract vc (gc j) (aer_fit_wiener_scale _ bb))
  (aer_fit_multiply_scale _ vc bb) off.
by rewrite mulr0 subr0 subrr.
Qed.
End FitRepair.
