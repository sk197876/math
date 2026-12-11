(** Federer (1969), 5.2.11, p. 548: the function G : R -> R,
      G(s) = |s|^3 / 6                  if m is odd,
      G(s) = s^2 [log(s^2) - 3] / 4     if m is even,
    with its derivatives on R ~ {0}
      G'(s) = s |s| / 2,  G''(s) = |s|          (m odd),
      G'(s) = s log|s| - s,  G''(s) = log|s|    (m even).
    The parity is the boolean argument [odd]. We prove the two
    differentiations on R ~ {0}, the continuity of G'' there, the
    agreement of G with the profile |s|^lambda (alpha + beta log|s|)
    of 5.2.9 (lambda = 3 resp. 2), and the resulting formulae
      L[(G o xi) y](x) = G''[xi(x)] S_xi(y),
      Lap(G o xi)(x) = G''[xi(x)] |xi|^2
    for x not in ker xi, from the general case in
    EllipticSymbolProfile.v. In the even case G is written as
    s^2 log|s| / 2 - 3 s^2 / 4, which equals s^2 [log(s^2) - 3] / 4
    because log(s^2) = 2 log|s| for s <> 0. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations
  InnerProductUP EuclideanInnerProduct InnerNorm HilbertFormCompactness
  FiniteCoordinates RealNormUP NormDifferentialUP NormDifferentialLocal
  NormDifferentialLinear NormDifferentialArithmetic
  NormHigherCurveDerivativeUP ScalarCoefficientLinearAlgebra
  ScalarPowerDifferential RealExponentialUP RealExponentialSealed
  RealLogarithmDifferential RealPower RealPowerNaturalHausdorff
  NormRegularity NormIteratedDirectionalUP SphereIntegralProfile
  SymmetricForms EllipticSystemForms EllipticSymbolOperator
  EllipticSymbolProfile.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section KernelProfile.
Variable R : realType.
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation log := (@RealExponential.logarithm R).
Local Notation nonzero := (fun s : R => is_true (s != 0)).
Local Notation scm := (@scalar_coefficient_linear_map R R^o).

(** Source for [elliptic_kernel_profile]: Federer 5.2.11, p. 548,
    the function G (j = 0) and its derivatives G' (j = 1) and
    G'' (j = 2) on R ~ {0}; [odd] is the parity of m. *)
Definition elliptic_kernel_profile (odd : bool) (j : nat) (s : R) : R :=
  if odd then
    if j is 0 then 6^-1 * `|s| ^+ 3
    else if j is 1 then 2^-1 * (s * `|s|) else `|s|
  else
    if j is 0 then 2^-1 * (s ^+ 2 * log `|s|) + - (3 / 4) * s ^+ 2
    else if j is 1 then s * log `|s| + - 1 * s else log `|s|.

(** Source for [scalar_coefficient_bounded]: a linear map R -> R is
    bounded, Federer 3.1.1, p. 209. *)
Lemma scalar_coefficient_bounded (c : R) : norm_bounded_linear abs abs (scm c).
Proof.
exists `|c|; split=> // t.
by change (`|t * c| <= `|c| * `|t|); rewrite normrM mulrC.
Qed.

(** Source for [identity_nonzero_differential]: D(s |-> s) = 1,
    Federer 3.1.1, p. 209, on R ~ {0}. *)
Lemma identity_nonzero_differential (a : R) : a != 0 ->
  has_norm_differential abs abs nonzero (fun s : R => s) a (scm 1).
Proof.
move=> ha; split; first exact: nonzero_reals_interior.
  exact: scalar_coefficient_bounded.
move=> e he; exists 1; split=> // h _ _.
change (`|a + h - a - h * 1| <= e * `|h|).
have -> : a + h - a - h * 1 = 0 by ring.
by rewrite normr0 mulr_ge0 // ltW.
Qed.

(** Source for [absolute_nonzero_differential]: D|s| = sgn(a) at
    a <> 0, because |s| = sgn(a) s whenever |s - a| < |a|;
    Federer 3.1.1, p. 209. *)
Lemma absolute_nonzero_differential (a : R) : a != 0 ->
  has_norm_differential abs abs nonzero (fun s : R => `|s|) a
    (scm (Num.sg a)).
Proof.
move=> ha; split; first exact: nonzero_reals_interior.
  exact: scalar_coefficient_bounded.
move=> e he; exists `|a|; split; first by rewrite normr_gt0.
move=> h _ hh.
change (`| `|a + h| - `|a| - h * Num.sg a| <= e * `|h|).
have hn := ler_norm (- h); rewrite normrN in hn; have hp := ler_norm h.
suff -> : `|a + h| - `|a| - h * Num.sg a = 0.
  by rewrite normr0 mulr_ge0 // ltW.
rewrite neq_lt in ha; case/orP: ha=> ha.
- rewrite (ltr0_norm ha) in hh.
  rewrite (ltr0_norm ha) (ltr0_sg ha) ltr0_norm; first by ring.
  lra.
- rewrite (gtr0_norm ha) in hh.
  rewrite (gtr0_norm ha) (gtr0_sg ha) gtr0_norm; first by ring.
  lra.
Qed.

(** Source for [logarithm_nonzero_differential]: D log|s| = 1/a at
    a <> 0, by the chain rule 3.1.1(2), p. 210, and the derivative
    of the logarithm. *)
Lemma logarithm_nonzero_differential (a : R) : a != 0 ->
  has_norm_differential abs abs nonzero (fun s : R => log `|s|) a
    (scm a^-1).
Proof.
move=> ha.
have hpos : 0 < `|a| by rewrite normr_gt0.
have hlog := real_logarithm_differential hpos.
have hlin : real_logarithm_linear_term `|a| = scm `|a|^-1.
  by apply: hom_ext=> t; change (`|a|^-1 * t = t * `|a|^-1); rewrite mulrC.
rewrite hlin in hlog.
have hc := norm_curve_chain_on_domain hR (A := nonzero) (B := setT)
  (fun _ _ => Logic.I) (absolute_nonzero_differential ha) hlog.
have -> : a^-1 = Num.sg a *: (`|a|^-1 : R^o).
  change (a^-1 = Num.sg a * `|a|^-1).
  by rewrite [in LHS](numEsg a) invfM invr_sg.
exact: hc.
Qed.

(** Source for [kernel_profile_derivative]: Federer 5.2.11, p. 548,
    G' and G'' are the successive derivatives of G on R ~ {0}. *)
Lemma kernel_profile_derivative (odd : bool) (j : nat) (t : R) :
  (j < 2)%N -> t != 0 -> exists L : Hom R^o R^o,
    has_norm_differential abs abs nonzero (elliptic_kernel_profile odd j) t L /\
    forall s, L s = s *: (elliptic_kernel_profile odd j.+1 t : R^o).
Proof.
move=> hj ht.
have hsa : t * Num.sg t = `|t| by rewrite mulrC -normrEsg.
have hid := identity_nonzero_differential ht.
have habs := absolute_nonzero_differential ht.
have hlog := logarithm_nonzero_differential ht.
case: odd; case: j hj=> [|[|//]] _.
- have hp := norm_curve_power_differential 3 habs.
  have hs := norm_differential_scale hR hR (6^-1) hp.
  exists (6^-1 *: scm (3%:R * `|t| ^+ 2 * Num.sg t)); split; first exact: hs.
  move=> s; change (6^-1 * (s * (3%:R * `|t| ^+ 2 * Num.sg t)) =
    s * (2^-1 * (t * `|t|))).
  have h3 : `|t| ^+ 2 * Num.sg t = t * `|t|.
    by rewrite expr2 -mulrA [`|t| * Num.sg t]mulrC -numEsg mulrC.
  by rewrite -[3%:R * _ * _]mulrA h3; field.
- have hp := norm_curve_scalar_product hR hid habs.
  have hs := norm_differential_scale hR hR (2^-1) hp.
  exists (2^-1 *: scm (1 *: (`|t| : R^o) + t *: (Num.sg t : R^o))).
  split; first exact: hs.
  move=> s; change (2^-1 * (s * (1 * `|t| + t * Num.sg t)) = s * `|t|).
  by rewrite hsa; field.
- have hsq := norm_curve_power_differential 2 hid.
  have hp := norm_curve_scalar_product hR hsq hlog.
  have hs1 := norm_differential_scale hR hR (2^-1) hp.
  have hs2 := norm_differential_scale hR hR (- (3 / 4)) hsq.
  have hsum := norm_differential_add hR hs1 hs2.
  exists (2^-1 *: scm ((2%:R * t ^+ 1 * 1) *: (log `|t| : R^o) +
    t ^+ 2 *: (t^-1 : R^o)) + - (3 / 4) *: scm (2%:R * t ^+ 1 * 1)).
  split; first exact: hsum.
  move=> s; change (2^-1 * (s * ((2%:R * t ^+ 1 * 1) * log `|t| +
    t ^+ 2 * t^-1)) + - (3 / 4) * (s * (2%:R * t ^+ 1 * 1)) =
    s * (t * log `|t| + - 1 * t)).
  by field.
- have hp := norm_curve_scalar_product hR hid hlog.
  have hs := norm_differential_scale hR hR (- 1) hid.
  have hsum := norm_differential_add hR hp hs.
  exists (scm (1 *: (log `|t| : R^o) + t *: (t^-1 : R^o)) + - 1 *: scm 1).
  split; first exact: hsum.
  move=> s; change (s * (1 * log `|t| + t * t^-1) + - 1 * (s * 1) =
    s * log `|t|).
  by field.
Qed.

(** Source for [kernel_profile_second_class]: G'' is continuous on
    R ~ {0}, Federer 5.2.11, p. 548. *)
Lemma kernel_profile_second_class (odd : bool) :
  norm_class hR hR nonzero (elliptic_kernel_profile odd 2) 0.
Proof.
case: odd; [exact: absolute_value_nonzero_class|].
exact: logarithm_absolute_class.
Qed.

(** Source for [federer_5_2_11_kernel_odd]: Federer 5.2.11, p. 548,
    for m odd, G is the profile |s|^lambda (alpha + beta log|s|) of
    5.2.9 with lambda = 3, alpha = 1/6, beta = 0. *)
Theorem federer_5_2_11_kernel_odd (s : R) :
  elliptic_kernel_profile true 0 s = kernel_profile 3 (6^-1) 0 s.
Proof.
rewrite /kernel_profile real_power_natural_exponent //=.
by rewrite mul0r addr0 mulrC.
Qed.

(** Source for [federer_5_2_11_kernel_even]: Federer 5.2.11, p. 548,
    for m even, G(s) = s^2 [log(s^2) - 3] / 4 is the profile of 5.2.9
    with lambda = 2, alpha = -3/4, beta = 1/2. *)
Theorem federer_5_2_11_kernel_even (s : R) :
  elliptic_kernel_profile false 0 s = kernel_profile 2 (- (3 / 4)) (2^-1) s.
Proof.
rewrite /kernel_profile real_power_natural_exponent //= real_normK.
  by ring.
exact: num_real.
Qed.
End KernelProfile.

Section KernelOperator.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation e := (@coordinate_basis R m).
Local Notation dotX := (@euclidean_inner_product R m).
Local Notation abs := (fun t : R^o => `|t|).

(** Source for [federer_5_2_11_kernel_operator]: Federer 5.2.11,
    p. 548: L[(G o xi) y](x) = G''[xi(x)] S_xi(y) for x not in ker xi,
    and (G o xi) y is of class 2 there. *)
Theorem federer_5_2_11_kernel_operator (odd : bool) (A : S_m H R^o 2)
    (u : X) (y : Y) :
  is_elliptic_operator_value A (fun x => is_true (dotX x u != 0))
    (fun x => elliptic_kernel_profile odd 0 (dotX x u) *: y)
    (fun x => elliptic_kernel_profile odd 2 (dotX x u) *:
      elliptic_symbol A u y).
Proof.
apply: federer_5_2_11_profile_operator.
- exact: kernel_profile_derivative.
- exact: kernel_profile_second_class.
Qed.

(** Source for [federer_5_2_11_kernel_laplacian]: Federer 5.2.11,
    p. 548: Lap(G o xi)(x) = G''[xi(x)] |xi|^2 for x not in ker xi. *)
Theorem federer_5_2_11_kernel_laplacian (odd : bool) (u a : X) :
  dotX a u != 0 -> exists p : 'I_m -> R,
    (forall i, has_norm_iterated_directional abs
      (fun x => is_true (dotX x u != 0))
      (fun x => (elliptic_kernel_profile odd 0 (dotX x u) : R^o))
      [:: e i; e i] a (p i)) /\
    \sum_i p i = elliptic_kernel_profile odd 2 (dotX a u) * dotX u u.
Proof.
move=> ha.
apply: (@federer_5_2_11_profile_laplacian R m u (elliptic_kernel_profile odd)).
- exact: kernel_profile_derivative.
- exact: ha.
Qed.
End KernelOperator.
