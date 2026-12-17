(** Federer (1969), 4.5.15, p. 511. The example used by
    4.3.11, p. 448 has the radial profile
    log(log(max(1+r⁻¹, exp(1)))); its support radius,
    derivative, and blowup use that exact profile. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals lra ring.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormDifferentialLocal
  NormDifferentialArithmetic NormDifferentialLinear NormDifferentialChain
  ScalarCoefficientLinearAlgebra ScalarReciprocalDifferential NormHigherCurveDerivativeUP
  RealExponentialUP RealExponentialSealed RealExponentialLaws RealLogarithmDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCriticalLogProfile.
Variable R : realType.
Local Notation exp := (@RealExponential.exponential R).
Local Notation log := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation e := (exp 1).
Local Notation abs := (fun x : R^o => `|x|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation coef c := (@scalar_coefficient_linear_map R R^o c).

(** Source for [subgraph_critical_log_radius]: the radius
    1/(e−1) in Federer 4.5.15, p. 511. *)
Definition subgraph_critical_log_radius : R := (e-1)^-1.
Local Notation k := subgraph_critical_log_radius.

(** Source for [subgraph_critical_log_profile]: the original
    scalar function h(r) in Federer 4.5.15, p. 511. The
    boundary calculation uses only r>0. *)
Definition subgraph_critical_log_profile (r : R) : R := log (log (Num.max (1+r^-1) e)).
Local Notation h := subgraph_critical_log_profile.

(** Source for [subgraph_critical_log_decay]: the magnitude
    of h'(r) on (0,k), Federer 4.5.15, p. 511. *)
Definition subgraph_critical_log_decay (r : R) : R := (r*(r+1)*log (1+r^-1))^-1.
Local Notation D := subgraph_critical_log_decay.
Local Notation B := [set r : R^o | (0 < r < k)%R].

Local Lemma subgraph_critical_log_elarge : 2 < e.
Proof. exact: (real_exponential_strict_tangent laws (oner_neq0 R)). Qed.

(** Source for [subgraph_critical_log_radius_range]: Federer
    4.5.15, p. 511, uses k<1 in the integral with −log r. *)
Lemma subgraph_critical_log_radius_range : 0 < k < 1.
Proof.
have he := subgraph_critical_log_elarge.
have h1 : 1 < e-1 by lra.
have h0 : 0 < e-1 := lt_trans ltr01 h1.
by rewrite /k invr_gt0 h0 /= invf_lt1.
Qed.

Local Lemma subgraph_critical_log_strict x y : 0 < x -> 0 < y ->
  (log x < log y) = (x < y).
Proof. by move=> hx hy; rewrite !ltNge (real_logarithm_order hy hx). Qed.

(** Source for [subgraph_critical_log_profile_inner]: the
    derivative branch on (0,k) in Federer 4.5.15, p. 511. *)
Lemma subgraph_critical_log_profile_inner r : B r ->
  e < 1+r^-1 /\ h r = log (log (1+r^-1)).
Proof.
move=> /andP [hr hK].
have he : 0 < e-1 by have := subgraph_critical_log_elarge; lra.
have hInv : e-1 < r^-1.
  have hR : r*(e-1) < 1.
    by move: hK; rewrite /k -(div1r (e-1)) ltr_pdivlMr.
  by rewrite -(div1r r) ltr_pdivlMr // mulrC.
have hBig : e < 1+r^-1 by lra.
split; first exact: hBig.
by rewrite /h max_l ?ltW.
Qed.

(** Source for [subgraph_critical_log_profile_outer]: the
    vanishing branch beyond the support radius of the example
    of Federer 4.5.15, p. 511. *)
Lemma subgraph_critical_log_profile_outer r : k <= r -> h r = 0.
Proof.
move=> hkr.
have hk : 0 < k := (andP subgraph_critical_log_radius_range).1.
have hr : 0 < r := lt_le_trans hk hkr.
have hsmall : r^-1 <= e-1.
  have he : 0 < e-1 by have := subgraph_critical_log_elarge; lra.
  have hR : 1 <= r*(e-1).
    by move: hkr; rewrite /k -(div1r (e-1)) ler_pdivrMr.
  by rewrite -(div1r r) ler_pdivrMr // mulrC.
have hMax : 1+r^-1 <= e by lra.
by rewrite /h max_r // (real_logarithm_exponential laws) real_logarithm_one.
Qed.

(** Source for [subgraph_critical_log_profile_unbounded]: the
    original h tends to +∞ as r decreases to zero in Federer
    4.5.15, p. 511. An explicit positive radius lies below each
    prescribed logarithmic level. *)
Lemma subgraph_critical_log_profile_unbounded (M : R) : 0 <= M ->
  exists d : R, 0 < d /\ forall r, 0 < r < d -> M < h r.
Proof.
move=> hM.
pose A := exp (exp (M+1)).
have hA : 0 < A := real_exponential_positive laws _.
exists A^-1; split; first by rewrite invr_gt0.
move=> r /andP [hr hR].
have hI : A < r^-1.
  have he : r*A < 1 by move: hR; rewrite -(div1r A) ltr_pdivlMr.
  by rewrite -(div1r r) ltr_pdivlMr // mulrC.
have hPlus : r^-1 < 1+r^-1 by rewrite addrC ltrDl.
have hLt : A < Num.max (1+r^-1) e.
  apply: lt_le_trans (lt_trans hI hPlus) _.
  by rewrite le_max lexx.
have hOut : 0 < Num.max (1+r^-1) e := lt_trans hA hLt.
have hLog : exp (M+1) < log (Num.max (1+r^-1) e).
  by rewrite -(real_logarithm_exponential laws (exp (M+1))) subgraph_critical_log_strict.
have hL := real_exponential_positive laws (M+1).
have hFinal : M+1 < h r.
  by rewrite /h -(real_logarithm_exponential laws (M+1)) subgraph_critical_log_strict ?(lt_trans hL hLog).
have hM1 : M<M+1 by rewrite ltrDl.
exact: lt_trans hM1 hFinal.
Qed.

Local Lemma subgraph_critical_log_band_interior r : B r -> norm_domain_interior abs B r.
Proof.
move=> /andP [hr hk].
exists (Num.min r (k-r)).
split; first by rewrite lt_min hr subr_gt0.
move=> v; rewrite lt_min=> /andP [hv hvk].
apply/andP; split.
- have h := ler_norm (-v); rewrite normrN in h; lra.
- have h := ler_norm v; lra.
Qed.

(** Source for [subgraph_critical_log_profile_differential]: the
    derivative displayed in the radial integral calculation of
    Federer 4.5.15, p. 511. Apply the real chain rule of 3.1.11,
    p. 221, on the explicit open interval (0,k). *)
Theorem subgraph_critical_log_profile_differential r : B r ->
  has_norm_differential abs abs B h r (coef (-D r)).
Proof.
move=> hr.
have hin := subgraph_critical_log_band_interior hr.
have h0 := (andP hr).1.
have hNe : r != 0 := lt0r_neq0 h0.
have hInv := @norm_differential_restrict R R^o R^o abs abs (fun s => s != 0) B
  (fun s => s^-1) r _ (fun s hs => lt0r_neq0 (andP hs).1) hin
  (@scalar_reciprocal_differential R r hNe).
have hOne := @norm_differential_constant R R^o R^o abs abs hAbs hAbs B r (1:R) hin.
have hU := @norm_differential_add R R^o R^o abs abs hAbs B (fun _ => 1)
  (fun s => s^-1) r 0 _ hOne hInv.
rewrite add0r in hU.
have hU0 : 0 < 1+r^-1 by rewrite addr_gt0 ?ltr01 ?invr_gt0.
have hL := @norm_differential_chain R R^o R^o R^o abs abs abs hAbs hAbs hAbs
  B setT (fun s => 1+s^-1) log r _ _ hU (@real_logarithm_differential R _ hU0).
have hL' := @norm_differential_restrict R R^o R^o abs abs _ B _ r _
  (fun s hs => conj hs Logic.I) hin hL.
have hLog0 : 0 < log (1+r^-1).
  by rewrite -(@real_logarithm_one R) subgraph_critical_log_strict ?ltr01 // ltrDl invr_gt0.
have hLL := @norm_differential_chain R R^o R^o R^o abs abs abs hAbs hAbs hAbs
  B setT (fun s => log (1+s^-1)) log r _ _ hL' (@real_logarithm_differential R _ hLog0).
have hLL' := @norm_differential_restrict R R^o R^o abs abs _ B _ r _
  (fun s hs => conj hs Logic.I) hin hLL.
have eD : hom_comp (real_logarithm_linear_term (log (1+r^-1)))
    (hom_comp (real_logarithm_linear_term (1+r^-1)) (coef (-((r^-1)^+2)))) = coef (-D r).
  apply: hom_ext=> v; rewrite !hom_compE /real_logarithm_linear_term /D.
  change ((log (1+r^-1))^-1*((1+r^-1)^-1*(v*(-((r^-1)^+2)))) =
    v*(-((r*(r+1)*log (1+r^-1))^-1))).
  have hS : 0 < r+1 := addr_gt0 h0 ltr01.
  field; by repeat split; rewrite ?gt_eqF.
rewrite eD in hLL'.
exact: (@norm_differential_domain_agreement R R^o R^o abs abs hAbs B _ h r _
  (fun s hs => esym (@subgraph_critical_log_profile_inner s hs).2) hLL').
Qed.
End SubgraphCriticalLogProfile.
