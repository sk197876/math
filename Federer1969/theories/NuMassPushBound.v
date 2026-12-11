(** Federer (1969), 4.2.26, p. 430. The mass modulo nu of a
    Lipschitz image is at most Lip(f)^m times the mass modulo nu.
    Push the actual rectifiable approximants and their modulo-nu
    flat errors on the compact image indices, by pp. 424 and 426. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic LipschitzConstant SmoothCompactSet
  CurrentSpaces CurrentSupportGeometry CurrentMassSealed
  FlatCurrentsUP FlatCurrentUnion CurrentLipschitzCompactImage
  CurrentFlatLipschitzPushforwardSealed CurrentLipschitzFlatCoefficient
  CurrentLipschitzFlatCoefficientMonotone RectifiableCurrentApproximationUP
  RectifiableCurrentBasic RectifiableCurrentPushforward
  IntegralCurrentClassesUP IntegralCurrentInclusions
  IntegralCurrentUnionInclusions FlatChainsModNuSize FlatChainsModNuCongruence
  FlatChainsModNuMass FlatChainsModNuMassApprox FlatChainsModNuPushforward.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuMassPushBound.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R p).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R p)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY :=
  (inner_norm_real_norm (@euclidean_inner_productP R p)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Variables (U : set X) (V : set Y).
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hV : forall y, V y -> norm_domain_interior NY V y.
Variable f : X -> Y.
Hypothesis hImage : forall x, U x -> V (f x).
Hypothesis hLocal : @is_locally_metric_lipschitz R XT YT U f.
Variable nu : nat.
Local Notation KX := (smooth_compact_set hNX U).
Local Notation image K := (@current_lipschitz_compact_image R n p U V hU
  f hImage hLocal K).
Local Notation CX m := (@current_space R h2 n U hU m).
Local Notation CY m := (@current_space R h2 p V hV m).
Local Notation MX m := (@CurrentMass.value R h2 n m U hU).
Local Notation MY m := (@CurrentMass.value R h2 p m V hV).
Local Notation NXnu m := (@nu_mass R h2 n U hU nu m).
Local Notation NYnu m := (@nu_mass R h2 p V hV nu m).
Local Notation flat m := (@is_flat_current R h2 n m U hU).
Local Notation iflat m := (@is_integral_flat_current R h2 n U hU m).
Local Notation iflatK K m :=
  (@is_integral_flat_current_supported_in R h2 n U hU m K).
Local Notation rectX K m :=
  (@is_rectifiable_current_supported_in R h2 n m U hU K).
Local Notation rectY K m :=
  (@is_rectifiable_current_supported_in R h2 p m V hV K).
Local Notation FX K m := (@nu_flat_size R h2 n U hU K nu m).
Local Notation FY K m := (@nu_flat_size R h2 p V hV K nu m).
Local Notation push m T hT := (@CurrentFlatLipschitzPushforward.value
  R h2 n p m U V hU hV f hImage hLocal T hT).
Local Notation lip := (@is_metric_lipschitz_bound R XT YT).
Local Notation c m L := (current_lipschitz_flat_coefficient m L).

(** Source for [nu_pushforward_approximation_error]: the printed
    estimate for the modulo-nu flat size in Federer 4.2.26, p. 424,
    also holds with any upper Lipschitz bound on the compact set.
    This is used to carry the mass approximations in p. 430. *)
Lemma nu_pushforward_approximation_error (K : KX) m (D : CX m)
    (hD : flat m D) L :
  iflatK K m D -> lip (smooth_compact_carrier K) f L ->
  (FY (image K) m (push m D hD) <= (c m L)%:E * FX K m D)%E.
Proof.
move=> hDK hL.
have hLip := metric_lipschitz_of_bound hL.
pose l := metric_lipschitz_constant hLip.
have hLeast := metric_lipschitz_constant_specification hLip.
have hLe := @federer_4_2_26_pushforward_bound R h2 n p U V hU hV f
  hImage hLocal K nu m D hD l hDK hLeast.
apply: (le_trans hLe).
apply: lee_wpmul2r; first exact: nu_flat_size_nonnegative.
rewrite lee_fin.
exact: (@current_lipschitz_flat_coefficient_monotone R m l L
  (metric_lipschitz_constant_nonnegative hLip) hL.1
  (metric_lipschitz_constant_minimal hLip hL)).
Qed.

(** Source for [nu_pushforward_rectifiable_approximation]: the
    approximating current in 4.2.26, p. 426, pushes to a rectifiable
    current on the exact image index. Its mass and its modulo-nu
    error obey the estimates of pp. 371 and 424, as used on p. 430. *)
Lemma nu_pushforward_rectifiable_approximation (K : KX) m (T : CX m)
    (hT : flat m T) (Q : CX m) L (delta : R) :
  lip (smooth_compact_carrier K) f L -> rectX K m Q ->
  (FX K m ((T - Q)%R) <= delta%:E)%E ->
  exists P : CY m, rectY (image K) m P /\
    (FY (image K) m ((push m T hT - P)%R) <= (((c m L) * delta)%R)%:E)%E /\
    (MY m P <= (L ^+ m)%:E * MX m Q)%E.
Proof.
move=> hL hQ hErr.
have hQF : flat m Q.
  exists K; exact: rectifiable_current_flat_supported.
have hErrFinite := le_lt_trans hErr (ltry delta).
have hDK := @nu_flat_size_finite_integral_flat R h2 n U hU nu K m
  ((T - Q)%R) hErrFinite.
have hDF : flat m ((T - Q)%R).
  apply: integral_flat_current_is_flat; by exists K.
exists (push m Q hQF); split.
  exact: (@rectifiable_current_lipschitz_pushforward R h2 n p m U V hU hV
    f hImage hLocal K Q hQF hQ).
split; last exact: (@nu_flat_push_mass R h2 n p U V hU hV f hImage hLocal
  K m Q hQF L hQ hL).
rewrite -(@nu_flat_push_sub R h2 n p U V hU hV f hImage hLocal m
  T Q hT hQF hDF) EFinM.
apply: (le_trans (@nu_pushforward_approximation_error K m ((T - Q)%R)
  hDF L hDK hL)).
have hC0 : (0 <= (c m L)%:E)%E.
  rewrite lee_fin.
  exact: current_lipschitz_flat_coefficient_nonnegative hL.1.
exact: (lee_wpmul2l hC0 hErr).
Qed.

(** Source for [nu_mass_pushforward_from_approximations]: apply
    the least-mass law of Federer 4.2.26, p. 426, after pushing
    the approximants. This supplies the estimate on p. 430.
    Extended nonnegative distributivity keeps the same formula
    when the Lipschitz bound is zero or the source mass infinite. *)
Lemma nu_mass_pushforward_from_approximations m (T : CX m) (hT : flat m T) L :
  0 <= L ->
  (forall delta : R, 0 < delta -> exists (K : KX) (Q : CX m),
    lip (smooth_compact_carrier K) f L /\ rectX K m Q /\
    (FX K m ((T - Q)%R) <= delta%:E)%E /\
    (MX m Q <= NXnu m T + delta%:E)%E) ->
  (NYnu m (push m T hT) <= (L ^+ m)%:E * NXnu m T)%E.
Proof.
move=> hL0 hApprox.
apply: (@nu_mass_le R h2 p V hV nu m (push m T hT)) => e he.
pose C := c m L.
have hC0 : 0 <= C := current_lipschitz_flat_coefficient_nonnegative m hL0.
have hC1 : 0 < C + 1 := ltr_wpDl hC0 ltr01.
pose delta := e / (C + 1).
have hd : 0 < delta by rewrite /delta divr_gt0.
have hDelta : C * delta <= e.
  have hCLe : C <= C + 1 by rewrite lerDl ler01.
  apply: (le_trans (ler_wpM2r (ltW hd) hCLe)).
  by rewrite mulrC /delta divfK // gt_eqF.
have hPower : L ^+ m <= C.
  by rewrite /C /current_lipschitz_flat_coefficient le_max lexx.
have [K [Q [hL [hQ [hF hM]]]]] := hApprox delta hd.
have [P [hP [hErr hOrdinary]]] :=
  @nu_pushforward_rectifiable_approximation K m T hT Q L delta hL hQ hF.
exists (image K), P; split=> //; split.
  have hDE : (((C * delta)%R)%:E <= e%:E)%E by rewrite lee_fin.
  exact: (le_trans hErr hDE).
have hPower0 : (0 <= (L ^+ m)%:E)%E by rewrite lee_fin exprn_ge0.
apply: (le_trans hOrdinary (le_trans (lee_wpmul2l hPower0 hM) _)).
have hMass0 := @nu_mass_ge0 R h2 n U hU nu m T.
have hd0 : (0 <= delta%:E)%E by rewrite lee_fin ltW.
rewrite (ge0_muleDr _ hMass0 hd0) -EFinM.
apply: leeD (lexx _) _; rewrite lee_fin.
exact: (le_trans (ler_wpM2r (ltW hd) hPower) hDelta).
Qed.

(** Source for [federer_4_2_26_mass_pushforward_bound]: the mass
    estimate for Lipschitz images in Federer 4.2.26, p. 430.
    A global bound on the source open domain also bounds the map
    on every index selected in the least-mass law on p. 426. *)
Theorem federer_4_2_26_mass_pushforward_bound m (T : CX m) (hT : flat m T) L :
  iflat m T -> lip U f L ->
  (NYnu m (push m T hT) <= (L ^+ m)%:E * NXnu m T)%E.
Proof.
move=> hTF hL.
apply: (@nu_mass_pushforward_from_approximations m T hT L hL.1) => delta hd.
have [K [Q [hQ [hF hM]]]] :=
  (@federer_4_2_26_mass_least R h2 n U hU nu m T hTF).1 delta hd.
exists K, Q; split; last exact: conj hQ (conj hF hM).
exact: (@metric_lipschitz_bound_restrict R XT YT U
  (smooth_compact_carrier K) f L (smooth_compact_in_domain K) hL).
Qed.

(** Source for [federer_4_2_26_mass_pushforward_bound_on_compact]:
    the same estimate, Federer 4.2.26, p. 430, holds with a bound
    only on a compact K whose interior contains the support. The
    approximants of p. 426 can all be chosen in that K. *)
Corollary federer_4_2_26_mass_pushforward_bound_on_compact (K : KX) m
    (T : CX m) (hT : flat m T) L :
  iflat m T ->
  (forall x, @current_support R h2 n U hU m T x ->
    norm_domain_interior NX (smooth_compact_carrier K) x) ->
  lip (smooth_compact_carrier K) f L ->
  (NYnu m (push m T hT) <= (L ^+ m)%:E * NXnu m T)%E.
Proof.
move=> hTF hTK hL.
apply: (@nu_mass_pushforward_from_approximations m T hT L hL.1) => delta hd.
have [Q [hQ [hF hM]]] := @nu_mass_approx_step R h2 n U hU nu K m T delta
  hTF hTK hd.
exists K, Q; split=> //; split; last by split.
exact: integral_current_is_rectifiable_supported.
Qed.
End NuMassPushBound.
