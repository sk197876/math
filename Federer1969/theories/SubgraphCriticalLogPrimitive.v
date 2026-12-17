(** Federer (1969), 4.5.15, p. 511. The primitive of
    r^(-1)(-log r)^(-n), 0<r<1, with n>1. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals lra ring.
From Federer Require Import Hom RealNormUP NormClassOneUP NormClassOneLaws NormRegularity
  NormRegularityOperations NormRegularityBilinear NormClassZeroScalarProduct NormClassHigherDerivative
  NormDifferentialUP NormDifferentialLocal NormDifferentialLinear NormDifferentialChain NormDifferentialArithmetic
  ScalarCoefficientLinearAlgebra
  ScalarReciprocalDifferential NormHigherCurveDerivativeUP RealExponentialUP
  RealExponentialSealed RealExponentialLaws RealLogarithmDifferential RealPower
  RealPowerSuccessor RealPowerContinuity RealPowerNaturalHausdorff RealPowerDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCriticalLogPrimitive.
Variable R : realType.
Local Notation log := (@RealExponential.logarithm R).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation coef c := (@scalar_coefficient_linear_map R R^o c).
Local Notation A := [set r : R^o | (0 < r < 1)%R].

(** Source for [subgraph_critical_log_primitive]: the endpoint
    expression in the integral of Federer 4.5.15, p. 511,
    with dimension n=j+2. *)
Definition subgraph_critical_log_primitive j (r : R) : R :=
  (j.+1%:R)^-1 * real_power (-log r) (-j.+1%:R).

(** Source for [subgraph_critical_log_majorant_core]: the
    final radial integrand in Federer 4.5.15, p. 511. *)
Definition subgraph_critical_log_majorant_core j (r : R) : R :=
  r^-1 * ((-log r)^-1)^+j.+2.

Local Lemma critical_negative_log_positive (r : R) : A r -> 0 < -log r.
Proof.
move=> /andP [hr hr1].
by rewrite oppr_gt0 -(@real_logarithm_one R) ltNge
  (real_logarithm_order ltr01 hr) -ltNge.
Qed.

Local Lemma critical_log_interval_interior (r : R) : A r ->
  norm_domain_interior abs A r.
Proof.
move=> /andP [hr hr1].
exists (Num.min r (1-r)); split; first by rewrite lt_min hr subr_gt0.
move=> v; rewrite lt_min=> /andP [hv hv1]; apply/andP; split.
- have h := ler_norm (-v); rewrite normrN in h; lra.
- have h := ler_norm v; lra.
Qed.

Local Lemma critical_negative_log_power_differential (p r : R) : A r ->
  has_norm_differential abs abs A (fun x => real_power (-log x) p) r
    (coef (-(p*real_power (-log r) (p-1)*r^-1))).
Proof.
move=> hr.
have hDomain := critical_log_interval_interior hr.
have h := @norm_differential_restrict R R^o R^o abs abs setT A log r _
  (fun _ _ => Logic.I) hDomain (@real_logarithm_differential R r (andP hr).1).
have hNeg := @norm_differential_scale R R^o R^o abs abs hAbs hAbs A
  log r _ (-1) h.
have hNeg' : has_norm_differential abs abs A (fun x => -log x) r
    ((-1)*:real_logarithm_linear_term r).
  exact: (@norm_differential_domain_agreement R R^o R^o abs abs hAbs A _ _ r _
    (fun x _ => mulN1r (log x)) hNeg).
have hPos := critical_negative_log_positive hr.
have hChain := @norm_differential_chain R R^o R^o R^o abs abs abs hAbs hAbs hAbs
  A setT (fun x => -log x) (fun x => real_power x p) r _ _
  hNeg' (@real_power_differential R p _ hPos).
have hMap : hom_comp (real_power_linear_term p (-log r))
    ((-1)*:real_logarithm_linear_term r) =
    coef (-(p*real_power (-log r) (p-1)*r^-1)).
  apply: hom_ext=> v.
  rewrite hom_compE /real_power_linear_term /real_logarithm_linear_term.
  change ((p*real_power (-log r) (p-1))*((-1)*(r^-1*v)) =
    v * (- (p*real_power (-log r) (p-1)*r^-1))).
  ring.
rewrite hMap in hChain.
exact: (@norm_differential_restrict R R^o R^o abs abs _ A _ r _
  (fun y hy => conj hy Logic.I) hDomain hChain).
Qed.

Local Lemma critical_negative_log_power_nat j (r : R) : A r ->
  real_power (-log r) (-j%:R) = ((-log r)^-1)^+j.
Proof.
move=> hr; have hp := critical_negative_log_positive hr.
by rewrite real_power_negative_exponent // real_power_natural_exponent ?ltW // exprVn.
Qed.

(** Source for [subgraph_critical_log_primitive_differential]:
    finite differentiation of the displayed primitive in Federer
    4.5.15, p. 511. *)
Lemma subgraph_critical_log_primitive_differential j (r : R) : A r ->
  has_norm_differential abs abs A (subgraph_critical_log_primitive j) r
    (coef (subgraph_critical_log_majorant_core j r)).
Proof.
move=> hr.
have hD := critical_negative_log_power_differential (-j.+1%:R) hr.
have h := @norm_differential_scale R R^o R^o abs abs hAbs hAbs A
  (fun x => real_power (-log x) (-j.+1%:R)) r _ (j.+1%:R)^-1 hD.
have eCast : - (j.+1%:R : R) - 1 = - (j.+2%:R : R).
  by rewrite -opprD -[j.+2]addn1 natrD natr1.
have hMap : (j.+1%:R)^-1 *:
    coef (-(-j.+1%:R*real_power (-log r) (-j.+1%:R-1)*r^-1)) =
    coef (subgraph_critical_log_majorant_core j r).
  apply: hom_ext=> v; rewrite eCast (critical_negative_log_power_nat _ hr).
  change ((j.+1%:R)^-1 * (v * (-(-j.+1%:R*((-log r)^-1)^+j.+2*r^-1))) =
    v * (r^-1*((-log r)^-1)^+j.+2)).
  rewrite !mulNr opprK.
  have e : (j.+1%:R)^-1*(v*(j.+1%:R*((-log r)^-1)^+j.+2*r^-1)) =
      ((j.+1%:R)^-1*j.+1%:R)*(v*(r^-1*((-log r)^-1)^+j.+2)).
    ring.
  by rewrite e mulVf ?pnatr_eq0 // mul1r.
by rewrite hMap in h.
Qed.

(** Source for [subgraph_critical_log_majorant_class_zero]:
    continuity on positive compact radial segments in the last
    integral of Federer 4.5.15, p. 511. *)
Lemma subgraph_critical_log_majorant_class_zero j :
  norm_class_zero abs abs A (subgraph_critical_log_majorant_core j).
Proof.
have hInv r (hr : A r) :=
  @norm_differential_restrict R R^o R^o abs abs [set t : R^o | t!=0] A
    (fun x => x^-1) r _ (fun x hx => lt0r_neq0 (andP hx).1)
    (critical_log_interval_interior hr)
    (@scalar_reciprocal_differential R r (lt0r_neq0 (andP hr).1)).
have hPower r (hr : A r) := critical_negative_log_power_differential (-j.+2%:R) hr.
have hF := @norm_everywhere_differentiable_class_zero R R^o R^o abs abs hAbs A _ _ hInv.
have hG := @norm_everywhere_differentiable_class_zero R R^o R^o abs abs hAbs A _ _ hPower.
have hProd := @norm_class_zero_scalar_product R R^o R^o abs abs hAbs A _ _ hF hG.
have hEq r (hr : A r) : r^-1*real_power (-log r) (-j.+2%:R) =
    subgraph_critical_log_majorant_core j r.
  by rewrite /subgraph_critical_log_majorant_core (critical_negative_log_power_nat _ hr).
exact: (@norm_class_zero_domain_agreement R R^o R^o abs abs A _ _ hEq hProd).
Qed.
End SubgraphCriticalLogPrimitive.
