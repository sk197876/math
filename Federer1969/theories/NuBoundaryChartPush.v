(** Federer (1969), 4.2.15, p. 413, and 4.2.26, pp. 424,
    430. The chart maps act on the integral flat currents
    and on their congruence classes. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet CurrentSpaces CurrentBoundary
  CurrentSupportGeometry FlatCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentMonotone IntegralCurrentInclusions OpenLocalLipschitzCompact
  LipschitzUP LipschitzBasic LipschitzConstantSealed
  CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic FlatChainsModNuCongruence
  FlatChainsModNuMass FlatChainsModNuSize FlatChainsModNuPushforward
  FlatChainsModNuSplit
  NuMassPushBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryChartPush.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p nu : nat.
Local Notation X d := (R_n R d).
Local Notation NX d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hNX d)).
Local Notation Full d := (@setT (X d)).
Local Notation hFull d := (fun (x : X d) (_ : True) =>
  norm_full_domain_interior (NX d) x).
Local Notation C d m := (@current_space R h2 d (Full d) (hFull d) m).
Local Notation Flat d m := (@is_flat_current R h2 d m (Full d) (hFull d)).
Local Notation IF d K m :=
  (@is_integral_flat_current_supported_in R h2 d (Full d) (hFull d) m K).
Local Notation GIF d m :=
  (@is_integral_flat_current R h2 d (Full d) (hFull d) m).
Local Notation Cong d m := (@nu_congruent R h2 d (Full d) (hFull d) nu m).
Local Notation Fnu d K m := (@nu_flat_size R h2 d (Full d) (hFull d) K nu m).
Local Notation Mnu d m := (@nu_mass R h2 d (Full d) (hFull d) nu m).
Variable f : X n -> X p.
Hypothesis hLocal : @is_locally_metric_lipschitz R (XT n) (XT p) (Full n) f.
Local Notation hImage := (fun (x : X n) (_ : True) => (Logic.I : Full p (f x))).
Local Notation Push m := (@CurrentFlatLipschitzPushforward.value R h2 n p m
  (Full n) (Full p) (hFull n) (hFull p) f hImage hLocal).

(** Source for [nu_boundary_chart_push_integral_flat]: the chart push
    on p. 413 of Federer 4.2.15 is applicable to the integral flat
    representatives of 4.2.26, p. 424. Apply the compact law to a
    compact containing the original integral flat decomposition. *)
Lemma nu_boundary_chart_push_integral_flat m (T : C n m) (hT : Flat n m T) :
  GIF n m T -> GIF p m (Push m T hT).
Proof.
move=> [K hK].
exists (@current_lipschitz_compact_image R n p (Full n) (Full p)
  (hFull n) f hImage hLocal K).
exact: (@nu_flat_push_integral_flat R h2 n p (Full n) (Full p)
  (hFull n) (hFull p) f hImage hLocal K m T hT hK).
Qed.

(** Source for [nu_boundary_chart_push_congruent]: Federer 4.2.26,
    p. 424, the compact flat bound sends a null difference to a
    null difference and thus applies to the chart images on p. 413. *)
Lemma nu_boundary_chart_push_congruent m (T S : C n m)
    (hT : Flat n m T) (hS : Flat n m S) :
  GIF n m T -> GIF n m S -> Cong n m T S ->
  Cong p m (Push m T hT) (Push m S hS).
Proof.
move=> hTI hSI [K hK0].
have [J hJ] := nu_gif_sub hTI hSI.
pose L := smooth_compact_union K J.
have hKL : smooth_compact_carrier K `<=` smooth_compact_carrier L
  by move=> x hx; left.
have hJL : smooth_compact_carrier J `<=` smooth_compact_carrier L
  by move=> x hx; right.
have hTLS : IF n L m (T - S) :=
  @integral_flat_current_compact_monotone R h2 n (Full n) (hFull n)
    J L hJL m (T - S) hJ.
have hFL : Flat n m (T - S) := nu_flat_if_flat hTLS.
have hL0 := @nu_flat_size_mono R h2 n (Full n) (hFull n) nu K L
  m (T - S) hKL.
rewrite hK0 in hL0.
have eL : Fnu n L m (T - S) = 0%E.
  by apply/eqP; rewrite eq_le hL0 nu_flat_size_nonnegative.
have hL := @norm_open_local_lipschitz_compact R (X n) (X p)
  (NX n) (NX p) (hNX n) (hNX p) (Full n) f
  (smooth_compact_carrier L) (hFull n) hLocal (smooth_compact_is_compact L)
  (smooth_compact_in_domain L).
have [a hA] := hL.
have hLip : @is_metric_lipschitz R (XT n) (XT p)
    (smooth_compact_carrier L) f by exists a.
pose b := LipschitzConstant.value hLip.
have hB := LipschitzConstant.laws hLip.
have hBound := @federer_4_2_26_pushforward_bound R h2 n p
  (Full n) (Full p) (hFull n) (hFull p) f hImage hLocal L nu m
  (T - S) hFL b hTLS hB.
have ePush : Push m (T - S) hFL = Push m T hT - Push m S hS :=
  @nu_flat_push_sub R h2 n p (Full n) (Full p) (hFull n) (hFull p)
    f hImage hLocal m T S hT hS hFL.
exists (@current_lipschitz_compact_image R n p (Full n) (Full p)
  (hFull n) f hImage hLocal L).
rewrite ePush eL mule0 in hBound.
by apply/eqP; rewrite eq_le hBound nu_flat_size_nonnegative.
Qed.

(** Source for [nu_boundary_chart_push_difference_mass]: Federer
    4.2.15, p. 413, bounds the image of the mass error by the degree
    power of the chart Lipschitz bound. Here the image bound is that
    of Federer 4.2.26, p. 430, on the actual modular mass. *)
Lemma nu_boundary_chart_push_difference_mass m (T S : C n m)
    (hT : Flat n m T) (hS : Flat n m S) (L : R) :
  GIF n m T -> GIF n m S ->
  @is_metric_lipschitz_bound R (XT n) (XT p) (Full n) f L ->
  (Mnu p m (Push m T hT - Push m S hS) <=
    (L ^+ m)%:E * Mnu n m (T - S))%E.
Proof.
move=> hTI hSI hLip.
have hIF := nu_gif_sub hTI hSI.
have hF : Flat n m (T - S).
  have [K hK] := hIF.
  by exists K; exact: integral_flat_current_is_flat_supported.
have h := @federer_4_2_26_mass_pushforward_bound R h2 n p
  (Full n) (Full p) (hFull n) (hFull p) f hImage hLocal nu m
  (T - S) hF L hIF hLip.
have ePush : Push m (T - S) hF = Push m T hT - Push m S hS :=
  @nu_flat_push_sub R h2 n p (Full n) (Full p) (hFull n) (hFull p)
    f hImage hLocal m T S hT hS hF.
by rewrite -ePush.
Qed.
End NuBoundaryChartPush.
