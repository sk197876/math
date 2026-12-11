(** Federer (1969), 5.2.12, pp. 550–551. For b = 0, the radial map
    phi : R^m -> B(0,rho), the cutoff psi and the extension
    Omega = psi . (omega o phi). The file proves Lip(phi) <= 1, the
    Lipschitz bound 2/rho for psi, the extension and support properties
    of Omega, and Federer's Hölder estimate h_delta(Omega) <= 9 h_delta(omega)
    in the form of a bound for every pair of points. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP Bilinear InnerNorm InnerNormInequalities InnerMetric
  InnerCapRadiusBound HilbertFormCompactness RealNormUP NormMetric
  RealSeminormDifference RealPower RealPowerExponentOrder.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RadialProfiles.
Variable R : realType.
Variable rho : R.
Hypothesis hrho : (0 : R) < rho.

(** Source for [radial_retraction_factor]: Federer 5.2.12, p. 550,
    the factor of x in the definition of phi(x): 1 if |x| <= rho,
    2 rho |x|^-1 - 1 if rho < |x| < 2 rho and 0 if |x| >= 2 rho. *)
Definition radial_retraction_factor (t : R) : R :=
  if t <= rho then 1 else if t <= 2 * rho then 2 * rho / t - 1 else 0.

(** Source for [radial_retraction_profile]: Federer 5.2.12, p. 550,
    the norm |phi(x)| as a function of t = |x|. *)
Definition radial_retraction_profile (t : R) : R :=
  if t <= rho then t else if t <= 2 * rho then 2 * rho - t else 0.

(** Source for [radial_cutoff_profile]: Federer 5.2.12, p. 550,
    psi(x) = 1 if |x| <= rho, 3 - 2|x|/rho if rho < |x| < 3 rho/2 and
    0 if |x| >= 3 rho/2, as a function of t = |x|. *)
Definition radial_cutoff_profile (t : R) : R :=
  if t <= rho then 1 else if t <= 3 * rho / 2 then 3 - 2 * t / rho else 0.

(** Source for [radial_retraction_factor_bounds]: Federer 5.2.12,
    p. 550, the factor lies in the unit interval. *)
Lemma radial_retraction_factor_bounds (t : R) :
  0 <= radial_retraction_factor t <= 1.
Proof.
have hr := hrho.
rewrite /radial_retraction_factor.
case: ifP=> h1; first by rewrite ler01 lexx.
case: ifP=> h2; last by rewrite lexx ler01.
have ht : rho < t by rewrite ltNge h1.
have ht0 : 0 < t by exact: lt_trans hrho ht.
apply/andP; split.
  by rewrite subr_ge0 ler_pdivlMr // mul1r.
rewrite lerBlDr ler_pdivrMr //; lra.
Qed.

(** Source for [radial_retraction_profile_factor]: Federer 5.2.12,
    p. 550, |phi(x)| equals the factor times |x|. *)
Lemma radial_retraction_profile_factor (t : R) :
  0 <= t -> radial_retraction_factor t * t = radial_retraction_profile t.
Proof.
have hr := hrho.
move=> ht; rewrite /radial_retraction_factor /radial_retraction_profile.
case: ifP=> h1; first by rewrite mul1r.
case: ifP=> h2; last by rewrite mul0r.
have ht0 : t != 0 by apply: lt0r_neq0; apply: lt_trans hrho _; rewrite ltNge h1.
by rewrite mulrBl mul1r divfK.
Qed.

(** Source for [radial_retraction_profile_bounds]: Federer 5.2.12,
    p. 550, phi maps into B(0,rho) and |phi(x)| <= |x|. *)
Lemma radial_retraction_profile_bounds (t : R) :
  0 <= t -> 0 <= radial_retraction_profile t /\
    radial_retraction_profile t <= rho /\ radial_retraction_profile t <= t.
Proof.
have hr := hrho.
move=> ht; rewrite /radial_retraction_profile.
by case: (leP t rho)=> h1; [|case: (leP t (2 * rho))=> h2]; repeat split; lra.
Qed.

(** Source for [radial_retraction_profile_lipschitz]: Federer 5.2.12,
    p. 550, the profile of phi is Lipschitzian with constant 1. *)
Lemma radial_retraction_profile_lipschitz (s t : R) :
  `|radial_retraction_profile s - radial_retraction_profile t| <= `|s - t|.
Proof.
have hr := hrho.
have hA : s - t <= `|s - t| := ler_norm _.
have hB : t - s <= `|s - t| by rewrite distrC; exact: ler_norm.
rewrite ler_norml /radial_retraction_profile.
by case: (leP s rho)=> hs1; case: (leP t rho)=> ht1;
  case: (leP s (2 * rho))=> hs2; case: (leP t (2 * rho))=> ht2;
  rewrite /=; apply/andP; split; lra.
Qed.

(** Source for [radial_cutoff_profile_bounds]: Federer 5.2.12,
    p. 550, psi maps into the unit interval. *)
Lemma radial_cutoff_profile_bounds (t : R) : 0 <= radial_cutoff_profile t <= 1.
Proof.
have hr := hrho.
rewrite /radial_cutoff_profile.
case: ifP=> h1; first by rewrite ler01 lexx.
case: ifP=> h2; last by rewrite lexx ler01.
have ht1 : rho < t by rewrite ltNge h1.
have ht2 : t <= 3 * rho / 2 by rewrite h2.
have hk : 2 <= 2 * t / rho by rewrite ler_pdivlMr //; lra.
have hk' : 2 * t / rho <= 3 by rewrite ler_pdivrMr //; lra.
apply/andP; split; lra.
Qed.

(** Source for [radial_cutoff_profile_lipschitz]: Federer 5.2.12,
    p. 551, |psi(x) - psi(u)| <= 2 rho^-1 |x - u|. *)
Lemma radial_cutoff_profile_lipschitz (s t : R) :
  `|radial_cutoff_profile s - radial_cutoff_profile t| <=
    2 / rho * `|s - t|.
Proof.
have hr := hrho.
have hA : s - t <= `|s - t| := ler_norm _.
have hB : t - s <= `|s - t| by rewrite distrC; exact: ler_norm.
have hE (u : R) : rho * radial_cutoff_profile u =
    if u <= rho then rho else if u <= 3 * rho / 2 then 3 * rho - 2 * u else 0.
  rewrite /radial_cutoff_profile; case: ifP=> _; first by rewrite mulr1.
  case: ifP=> _; last by rewrite mulr0.
  by rewrite mulrBr [rho * (2 * u / rho)]mulrC divfK ?lt0r_neq0 // mulrC.
have key : `|rho * radial_cutoff_profile s - rho * radial_cutoff_profile t|
    <= 2 * `|s - t|.
  rewrite !hE ler_norml.
  by case: (leP s rho)=> hs1; case: (leP t rho)=> ht1;
    case: (leP s (3 * rho / 2))=> hs2; case: (leP t (3 * rho / 2))=> ht2;
    rewrite /=; apply/andP; split; lra.
rewrite -mulrBr normrM (gtr0_norm hrho) in key.
have hQ : 2 / rho * `|s - t| = (2 * `|s - t|) / rho by rewrite mulrAC.
by rewrite hQ ler_pdivlMr // mulrC.
Qed.

End RadialProfiles.

Section RadialMaps.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Variable rho : R.
Hypothesis hrho : (0 : R) < rho.

(** Source for [radial_retraction]: Federer 5.2.12, p. 550, the map
    phi : R^m -> B(0,rho), phi(x) = x if |x| <= rho, phi(x) = 0 if
    |x| >= 2 rho and phi(x) = (2 rho |x|^-1 - 1) x if rho < |x| < 2 rho. *)
Definition radial_retraction (x : X) : X :=
  radial_retraction_factor rho (N x) *: x.

(** Source for [radial_cutoff]: Federer 5.2.12, p. 550, the function
    psi : R^m -> {t : 0 <= t <= 1}. *)
Definition radial_cutoff (x : X) : R := radial_cutoff_profile rho (N x).

(** Source for [radial_retraction_norm]: Federer 5.2.12, p. 550,
    |phi(x)| is the profile of |x|. *)
Lemma radial_retraction_norm x :
  N (radial_retraction x) = radial_retraction_profile rho (N x).
Proof.
have [h0 _] := andP (radial_retraction_factor_bounds hrho (N x)).
rewrite /radial_retraction inner_normZ (ger0_norm h0).
exact: radial_retraction_profile_factor (inner_norm_nonnegative ip x).
Qed.

(** Source for [radial_retraction_ball]: Federer 5.2.12, p. 550,
    phi maps R^m into B(0,rho). *)
Lemma radial_retraction_ball x : N (radial_retraction x) <= rho.
Proof.
rewrite radial_retraction_norm.
by have [_ [h _]] := radial_retraction_profile_bounds hrho
  (inner_norm_nonnegative ip x).
Qed.

(** Source for [radial_retraction_inner]: Federer 5.2.12, p. 550,
    phi(x) = x if |x| <= rho. *)
Lemma radial_retraction_inner x : N x <= rho -> radial_retraction x = x.
Proof.
by move=> hx; rewrite /radial_retraction /radial_retraction_factor hx scale1r.
Qed.

(** Source for [radial_retraction_annulus]: Federer 5.2.12, p. 550,
    phi(x) = (2 rho |x|^-1 - 1) x and |phi(x)| = 2 rho - |x| if
    rho < |x| <= 2 rho. *)
Lemma radial_retraction_annulus_norm x :
  rho < N x -> N x <= 2 * rho -> N (radial_retraction x) = 2 * rho - N x.
Proof.
move=> h1 h2; rewrite radial_retraction_norm /radial_retraction_profile.
by rewrite (lt_geF h1) h2.
Qed.

(** Source for [radial_retraction_idempotent]: Federer 5.2.12, p. 550,
    phi is the identity on its image B(0,rho). *)
Lemma radial_retraction_idempotent x :
  radial_retraction (radial_retraction x) = radial_retraction x.
Proof. exact: radial_retraction_inner (radial_retraction_ball x). Qed.

(** Source for [radial_retraction_lipschitz]: Federer 5.2.12, p. 550,
    Lip(phi) = 1, in the form |phi(x) - phi(y)| <= |x - y|. *)
Lemma radial_retraction_lipschitz x y :
  N (radial_retraction x - radial_retraction y) <= N (x - y).
Proof.
pose s := N x; pose t := N y.
pose a := radial_retraction_factor rho s.
pose b := radial_retraction_factor rho t.
have hs : 0 <= s := inner_norm_nonnegative ip x.
have ht : 0 <= t := inner_norm_nonnegative ip y.
have /andP [ha0 ha1] : 0 <= a <= 1 := radial_retraction_factor_bounds hrho s.
have /andP [hb0 hb1] : 0 <= b <= 1 := radial_retraction_factor_bounds hrho t.
have hC : B x y <= s * t := inner_cauchy_upper ip x y.
have hP : (1 - a * b) * (s * t - B x y) >= 0.
  apply: mulr_ge0; last by rewrite subr_ge0.
  rewrite subr_ge0; have := ler_pM ha0 hb0 ha1 hb1; by rewrite mul1r.
have hL : (a * s - b * t) ^+ 2 <= (s - t) ^+ 2.
  rewrite -(real_normK (num_real (a * s - b * t)))
    -(real_normK (num_real (s - t))).
  rewrite ler_sqr ?nnegrE ?normr_ge0 //.
  rewrite /a /b !radial_retraction_profile_factor //.
  exact: radial_retraction_profile_lipschitz.
have hE : N (radial_retraction x - radial_retraction y) ^+ 2 =
    a ^+ 2 * s ^+ 2 + b ^+ 2 * t ^+ 2 - 2 * (a * b) * B x y.
  rewrite /radial_retraction -/s -/t -/a -/b inner_difference_square.
  rewrite !inner_normZ (ger0_norm ha0) (ger0_norm hb0).
  have hab : B (a *: x) (b *: y) = a * (b * B x y).
    by rewrite (bilZl (inner_bilinear ip)) (bilZr (inner_bilinear ip)).
  have hR (a' b' s' t' q : R) : (a' * s') ^+ 2 + (b' * t') ^+ 2 -
      2 * (a' * (b' * q)) = a' ^+ 2 * s' ^+ 2 + b' ^+ 2 * t' ^+ 2 -
      2 * (a' * b') * q by ring.
  by rewrite hab hR.
have hF : N (x - y) ^+ 2 = s ^+ 2 + t ^+ 2 - 2 * B x y.
  by rewrite inner_difference_square.
rewrite -(ler_sqr (inner_norm_nonnegative _ _) (inner_norm_nonnegative _ _)).
rewrite hE hF; nra.
Qed.

(** Source for [radial_cutoff_lipschitz]: Federer 5.2.12, p. 551,
    |psi(x) - psi(u)| <= 2 rho^-1 |x - u|. *)
Lemma radial_cutoff_lipschitz x y :
  `|radial_cutoff x - radial_cutoff y| <= 2 / rho * N (x - y).
Proof.
apply: le_trans (radial_cutoff_profile_lipschitz hrho (N x) (N y)) _.
apply: ler_wpM2l; first by rewrite divr_ge0 // ltW.
exact: (real_seminorm_absolute_difference (inner_norm_real_norm ip).1).
Qed.

(** Source for [radial_cutoff_bounds]: Federer 5.2.12, p. 550. *)
Lemma radial_cutoff_bounds x : 0 <= radial_cutoff x <= 1.
Proof. exact: radial_cutoff_profile_bounds. Qed.

(** Source for [radial_cutoff_inner]: Federer 5.2.12, p. 550,
    psi(x) = 1 if |x| <= rho. *)
Lemma radial_cutoff_inner x : N x <= rho -> radial_cutoff x = 1.
Proof. by move=> hx; rewrite /radial_cutoff /radial_cutoff_profile hx. Qed.

(** Source for [radial_cutoff_outer]: Federer 5.2.12, p. 550,
    psi(x) = 0 if |x| >= 3 rho/2. *)
Lemma radial_cutoff_outer x : 3 * rho / 2 <= N x -> radial_cutoff x = 0.
Proof.
have hr := hrho.
move=> hx; rewrite /radial_cutoff /radial_cutoff_profile.
have h1 : rho < N x by apply: lt_le_trans hx; lra.
rewrite (lt_geF h1).
case: (leP (N x) (3 * rho / 2))=> // h2.
have he : N x = 3 * rho / 2 by apply: le_anti; rewrite h2 hx.
have hr0 : rho != 0 := lt0r_neq0 hr.
by rewrite he; field.
Qed.

End RadialMaps.

Section RadialHolderEstimate.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm ip).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Variables rho delta c : R.
Hypothesis hrho : (0 : R) < rho.
Hypothesis hdelta : 0 < delta <= 1.
Hypothesis hc : 0 <= c.
Variable omega : X -> V.
Variable z0 : X.
Hypothesis hz0 : N z0 <= rho.
Hypothesis homega0 : omega z0 = 0.
Hypothesis hHolder : forall y y', N y <= rho -> N y' <= rho ->
  NV (omega y - omega y') <= c * real_power (N (y - y')) delta.

(** Source for [radial_holder_extension]: Federer 5.2.12, p. 550,
    Omega = psi . (omega o phi). *)
Definition radial_holder_extension (x : X) : V :=
  radial_cutoff rho x *: omega (radial_retraction rho x).

Local Notation Omega := radial_holder_extension.
Local Notation phi := (radial_retraction rho).
Local Notation psi := (radial_cutoff rho).

Let hN := inner_norm_real_norm ip.

(** Source for [radial_holder_extension_agrees]: Federer 5.2.12,
    p. 550, Omega extends omega. *)
Lemma radial_holder_extension_agrees x : N x <= rho -> Omega x = omega x.
Proof.
move=> hx; rewrite /radial_holder_extension radial_retraction_inner //.
by rewrite radial_cutoff_inner // scale1r.
Qed.

(** Source for [radial_holder_extension_outer]: Federer 5.2.12,
    p. 550, Omega vanishes outside U(0, 3 rho/2). *)
Lemma radial_holder_extension_outer x : 3 * rho / 2 <= N x -> Omega x = 0.
Proof.
by move=> hx; rewrite /radial_holder_extension radial_cutoff_outer // scale0r.
Qed.

(** Source for [radial_holder_omega_bound]: Federer 5.2.12, p. 550,
    |omega(y)| <= h_delta(omega) (2 rho)^delta on B(0,rho), from
    0 in im omega. *)
Lemma radial_holder_omega_bound y :
  N y <= rho -> NV (omega y) <= c * real_power (2 * rho) delta.
Proof.
move=> hy; have [hd _] := andP hdelta.
have h := hHolder hy hz0; rewrite homega0 subr0 in h.
apply: le_trans h _; apply: ler_wpM2l=> //.
apply: real_power_monotone=> //; first exact: inner_norm_nonnegative.
apply: le_trans (inner_norm_triangle ip _ _) _.
have hz := hz0; rewrite inner_normN; lra.
Qed.

(** Source for [radial_holder_extension_bound]: Federer 5.2.12,
    p. 550, |Omega(x)| <= |omega(phi(x))| <= h_delta(omega)(2 rho)^delta. *)
Lemma radial_holder_extension_bound x :
  NV (Omega x) <= c * real_power (2 * rho) delta.
Proof.
rewrite /radial_holder_extension (real_seminorm_scale hNV.1).
have [h0 h1] := andP (radial_cutoff_bounds hrho x).
rewrite (ger0_norm h0).
apply: le_trans (radial_holder_omega_bound (radial_retraction_ball hrho x)).
have := ler_wpM2r (real_seminorm_nonnegative hNV.1 (omega (phi x))) h1.
by rewrite mul1r.
Qed.

(** Source for [radial_holder_composition]: Federer 5.2.12, p. 550,
    h_delta(omega o phi) = h_delta(omega), in the form of the bound
    for all pairs of points, since Lip(phi) = 1. *)
Lemma radial_holder_composition x u :
  NV (omega (phi x) - omega (phi u)) <= c * real_power (N (x - u)) delta.
Proof.
have [hd _] := andP hdelta.
apply: le_trans (hHolder (radial_retraction_ball hrho x)
  (radial_retraction_ball hrho u)) _.
apply: ler_wpM2l=> //; apply: real_power_monotone=> //.
  exact: inner_norm_nonnegative.
exact: radial_retraction_lipschitz.
Qed.

(** Source for [radial_holder_power_scale]: the elementary inequality
    used for the constant 9 in Federer 5.2.12, p. 551: if 0 <= d <= 4 rho,
    then 2 rho^-1 d (2 rho)^delta <= 8 d^delta. *)
Lemma radial_holder_power_scale (d : R) :
  0 <= d -> d <= 4 * rho ->
  2 / rho * d * real_power (2 * rho) delta <= 8 * real_power d delta.
Proof.
have hr := hrho.
move=> hd0 hd; have [hd1 hd2] := andP hdelta.
pose t := d / (2 * rho).
have h2r : 0 < 2 * rho by rewrite mulr_gt0 ?ltr0n.
have ht0 : 0 <= t by rewrite divr_ge0 // ltW.
have hdt : d = t * (2 * rho) by rewrite /t divfK ?lt0r_neq0.
have hP : real_power d delta =
    real_power t delta * real_power (2 * rho) delta.
  by rewrite hdt real_power_product // ltW.
have hT : t <= 2 * real_power t delta.
  have [ht1|ht1] := leP t 1.
    have h := real_power_exponent_order_below_one ht0 ht1 hd1 hd2.
    rewrite real_power_one_exponent // in h.
    have := real_power_nonnegative t delta; lra.
  have h := real_power_exponent_order_above_one (ltW ht1) (ltW hd1).
  rewrite real_power_zero_exponent in h.
  have ht2 : t <= 2.
    by rewrite /t ler_pdivrMr //; lra.
  by apply: le_trans ht2 _; rewrite -[X in X <= _]mulr1; apply: ler_wpM2l.
have hq := real_power_nonnegative (2 * rho) delta.
have hE : 2 / rho * d = 4 * t.
  have hr0 : rho != 0 := lt0r_neq0 hr.
  by rewrite /t; field.
rewrite hE hP mulrA.
apply: ler_wpM2r=> //; lra.
Qed.

(** Source for [radial_holder_extension_holder_near]: Federer 5.2.12,
    p. 551, the estimate for |x| <= 3 rho/2. *)
Lemma radial_holder_extension_holder_near x u :
  N x <= 3 * rho / 2 ->
  NV (Omega x - Omega u) <= 9 * c * real_power (N (x - u)) delta.
Proof.
have hcc := hc.
have hr := hrho.
move=> hx; have [hd1 hd2] := andP hdelta.
have hD0 := inner_norm_nonnegative ip (x - u).
have hP0 := real_power_nonnegative (N (x - u)) delta.
have [hu|hu] := leP (N u) (2 * rho).
  have hxu : N (x - u) <= 4 * rho.
    apply: le_trans (inner_norm_triangle ip _ _) _.
    rewrite inner_normN; lra.
  have hSplit : Omega x - Omega u =
      (psi x - psi u) *: omega (phi x)
      + psi u *: (omega (phi x) - omega (phi u)).
    rewrite /radial_holder_extension scalerBl scalerBr addrA subrK //.
  rewrite hSplit.
  apply: le_trans (real_seminorm_triangle hNV.1 _ _) _.
  rewrite !(real_seminorm_scale hNV.1).
  have [hu0 hu1] := andP (radial_cutoff_bounds hrho u).
  rewrite (ger0_norm hu0).
  have h1 : `|psi x - psi u| * NV (omega (phi x)) <=
      2 / rho * N (x - u) * (c * real_power (2 * rho) delta).
    apply: ler_pM; first exact: normr_ge0.
    - exact: real_seminorm_nonnegative hNV.1 _.
    - exact: radial_cutoff_lipschitz.
    - exact: radial_holder_omega_bound (radial_retraction_ball hrho x).
  have h2 : psi u * NV (omega (phi x) - omega (phi u)) <=
      c * real_power (N (x - u)) delta.
    apply: le_trans (ler_wpM2r (real_seminorm_nonnegative hNV.1 _) hu1) _.
    rewrite mul1r; exact: radial_holder_composition.
  have h3 := radial_holder_power_scale hD0 hxu.
  have h4 : 2 / rho * N (x - u) * (c * real_power (2 * rho) delta) <=
      8 * c * real_power (N (x - u)) delta.
    have h5 := ler_wpM2l hcc h3.
    have e1 (A P : R) : A * (c * P) = c * (A * P) by ring.
    have e2 (Q : R) : 8 * c * Q = c * (8 * Q) by ring.
    by rewrite e1 e2.
  lra.
have hU : Omega u = 0 by apply: radial_holder_extension_outer; lra.
rewrite hU subr0.
apply: le_trans (radial_holder_extension_bound x) _.
have hxu : rho / 2 <= N (x - u).
  have h := real_seminorm_difference_le hN.1 u x.
  rewrite (real_seminorm_subtract hN.1) in h; lra.
have hB : real_power (2 * rho) delta <= 4 * real_power (N (x - u)) delta.
  have h4 : 2 * rho <= 4 * N (x - u) by lra.
  apply: le_trans (real_power_monotone _ h4 hd1) _.
    by rewrite mulr_ge0 ?ltW.
  rewrite real_power_product ?ler0n //.
  apply: ler_wpM2r=> //.
  have h := real_power_exponent_order_above_one (ler1n R 4) hd2.
  by rewrite real_power_one_exponent ?ler0n // in h.
have h9 : 4 * real_power (N (x - u)) delta <= 9 * real_power (N (x - u)) delta.
  by apply: ler_wpM2r=> //; rewrite ler_nat.
rewrite (mulrC 9 c) -mulrA; apply: ler_wpM2l=> //; exact: le_trans hB h9.
Qed.

(** Source for [radial_holder_extension_holder]: Federer 5.2.12,
    p. 551, |Omega(x) - Omega(u)| <= 9 h_delta(omega) |x - u|^delta
    for all x, u in R^m. *)
Lemma radial_holder_extension_holder x u :
  NV (Omega x - Omega u) <= 9 * c * real_power (N (x - u)) delta.
Proof.
have [hx|hx] := leP (N x) (3 * rho / 2).
  exact: radial_holder_extension_holder_near.
have [hu|hu] := leP (N u) (3 * rho / 2).
  rewrite (real_seminorm_subtract hNV.1) (real_seminorm_subtract hN.1).
  exact: radial_holder_extension_holder_near.
rewrite !radial_holder_extension_outer ?subrr ?real_seminorm_zero; try lra.
  by rewrite mulr_ge0 ?real_power_nonnegative // mulr_ge0 ?ler0n.
exact: hNV.1.
Qed.

End RadialHolderEstimate.
