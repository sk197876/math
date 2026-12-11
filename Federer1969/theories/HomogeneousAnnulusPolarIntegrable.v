(** Federer (1969), 5.2.8(1), (3), (5), p. 544: a positively
    homogeneous scalar kernel which is measurable and bounded on the
    unit sphere is summable on every measurable set contained in an
    annulus B(0,rho)-B(0,eps) with eps>0, whatever its degree. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions
  RealPower RealPowerSuccessor MeasureUP MeasureIntegralUP MeasurableFunctionUP
  EssentialKernelRealCutoffMeasurable EssentialKernelRadialPowerIntegral
  VectorDaniellPairingMeasurability SummableRealFunctionUP SummableRealArithmetic
  ExtendedRealOrderTopology EssentialHomogeneityUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [real_power_inverse_exponent]: Federer 5.2.8, p. 544,
    supporting the comparison of r^lambda for negative lambda on the
    annulus. *)
Lemma real_power_inverse_exponent (R : realType) (x p : R) :
  0 < x -> real_power x p = (real_power x (-p))^-1.
Proof.
move=> hx.
have h := @real_power_add_exponents_positive R x p (-p) hx.
rewrite subrr real_power_zero_exponent in h.
have hn : real_power x (-p) != 0 := lt0r_neq0 (real_power_strictly_positive (-p) hx).
apply: (mulIf hn); by rewrite -h mulVf.
Qed.

(** Source for [real_power_annulus_bound]: Federer 5.2.8, p. 544.
    On an annulus eps<=r<=rho the power r^lambda is at most
    eps^lambda+rho^lambda, for every real lambda. *)
Lemma real_power_annulus_bound (R : realType) (p e r rho : R) :
  0 < e -> e <= r -> r <= rho -> real_power r p <= real_power e p + real_power rho p.
Proof.
move=> he her hrr.
have hr : 0 < r := lt_le_trans he her.
case: (ltgtP 0 p)=> hp.
- apply: le_trans (real_power_monotone (ltW hr) hrr hp) _.
  by rewrite lerDr real_power_nonnegative.
- have hq : 0 < -p by rewrite oppr_gt0.
  have hMono := real_power_monotone (ltW he) her hq.
  have hle : real_power r p <= real_power e p.
    rewrite (real_power_inverse_exponent p hr) (real_power_inverse_exponent p he).
    by rewrite lef_pV2 ?posrE ?real_power_strictly_positive.
  apply: le_trans hle _; by rewrite lerDl real_power_nonnegative.
- rewrite -hp !real_power_zero_exponent; by rewrite lerDl ler01.
Qed.

Section AnnulusPolarIntegrable.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Variable f : X -> R^o.

(** Source for [homogeneous_annulus_integrable]: Federer 5.2.8,
    p. 544. In the annular integrals of (1), (3) and (5) the kernel is
    bounded, since |K(w)| = |w|^lambda |K(w/|w|)| and eps<|w|<=rho.
    A bounded measurable function on a set of finite measure is
    summable. *)
Theorem homogeneous_annulus_integrable (A : set X) degree B e rho :
  (0 < m)%N -> 0 < e -> e <= rho ->
  measure_measurable mu A -> (forall x, A x -> e < N x /\ N x <= rho) ->
  is_measure_measurable_function mu (real_total_integrand f) ->
  kernel_positively_homogeneous degree f ->
  (forall u, N u = 1 -> `|f u| <= B) ->
  exists c : R, is_measure_integral mu
    (real_total_integrand (fun x => if pselect (A x) then f x else 0)) c%:E.
Proof.
move=> hDim he her hA hAnn hf hHom hB.
have hMeas := @kernel_real_cutoff_measurable R X mu hm A f hA hf.
have hrho : 0 < rho := lt_le_trans he her.
pose C := `|B| * (real_power e degree + real_power rho degree).
have hC : 0 <= C by rewrite /C mulr_ge0 // addr_ge0 // real_power_nonnegative.
pose G0 := @essential_kernel_ball_power_integrand R m 0 rho.
have hm0 : 0 < m%:R + (0 : R) by rewrite addr0 ltr0n.
have hG0 := @essential_kernel_ball_power_integral R m 0 rho hDim hm0 hrho.
have hG := @real_total_integral_scale R X mu hm _ _ C hG0.
have hBound x : `|(if pselect (A x) then f x else 0)| <= C * G0 x.
  case: (pselect (A x))=> hAx; last first.
    rewrite normr0 mulr_ge0 // /G0 /essential_kernel_ball_power_integrand.
    case: ifP=> _; [exact: real_power_nonnegative|exact: lexx].
  have [hex hxr] := hAnn x hAx.
  have hx : 0 < N x := lt_trans he hex.
  have hx0 : x != 0 by rewrite -(@real_norm_positive R X N hN.1 hN.2).
  have hG0x : G0 x = 1.
    by rewrite /G0 /essential_kernel_ball_power_integrand hx hxr /= real_power_zero_exponent.
  pose u := (N x)^-1 *: x.
  have hu : N u = 1.
    by rewrite /u (real_seminorm_scale hN.1) gtr0_norm ?invr_gt0 // mulVf ?lt0r_neq0.
  have hu0 : u != 0 by rewrite -(@real_norm_positive R X N hN.1 hN.2) hu ltr01.
  have hxu : x = N x *: u by rewrite /u scalerA mulfV ?lt0r_neq0 // scale1r.
  have hfx : f x = real_power (N x) degree * f u.
    have h := hHom u (N x) hu0 hx; rewrite -hxu in h; exact h.
  rewrite hfx normrM (ger0_norm (real_power_nonnegative _ _)) hG0x mulr1 /C mulrC.
  apply: ler_pM; [exact: normr_ge0|exact: real_power_nonnegative| |].
  - exact: le_trans (hB u hu) (ler_norm B).
  - exact: real_power_annulus_bound he (ltW hex) hxr.
have [c [hc _]] := @real_total_dominated_integral R X mu hm _ _ _ hMeas hG hBound.
by exists c.
Qed.
End AnnulusPolarIntegrable.
