(** Federer (1969), 4.2.26, p. 424. Open-domain Lipschitz
    maps act on integral flat congruence classes, also when a
    chart starts or ends in the original open U of the local
    modular constancy statement on p. 432. *)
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

Section NuSubmanifoldOpenPush.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p nu : nat.
Local Notation X d := (R_n R d).
Local Notation NX d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hNX d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hNX d)).
Variables (U : set (X n)) (V : set (X p)).
Hypothesis hU : forall x, U x -> norm_domain_interior (NX n) U x.
Hypothesis hV : forall y, V y -> norm_domain_interior (NX p) V y.
Local Notation CU m := (@current_space R h2 n U hU m).
Local Notation CV m := (@current_space R h2 p V hV m).
Local Notation FlatU m := (@is_flat_current R h2 n m U hU).
Local Notation IF m K :=
  (@is_integral_flat_current_supported_in R h2 n U hU m K).
Local Notation GIFU m := (@is_integral_flat_current R h2 n U hU m).
Local Notation GIFV m := (@is_integral_flat_current R h2 p V hV m).
Local Notation CongU m := (@nu_congruent R h2 n U hU nu m).
Local Notation CongV m := (@nu_congruent R h2 p V hV nu m).
Local Notation Fnu K m := (@nu_flat_size R h2 n U hU K nu m).
Variable f : X n -> X p.
Hypothesis hImage : forall x, U x -> V (f x).
Hypothesis hLocal : @is_locally_metric_lipschitz R (XT n) (XT p) U f.
Local Notation Push m := (@CurrentFlatLipschitzPushforward.value R h2 n p m
  U V hU hV f hImage hLocal).

(** Source for [nu_submanifold_open_push_integral_flat]: the chart push
    on p. 413 of Federer 4.2.15 is applicable to the integral flat
    representatives of 4.2.26, p. 424. Apply the compact law to a
    compact containing the original integral flat decomposition. *)
Lemma nu_submanifold_open_push_integral_flat m (T : CU m) (hT : FlatU m T) :
  GIFU m T -> GIFV m (Push m T hT).
Proof.
move=> [K hK].
exists (@current_lipschitz_compact_image R n p U V
  hU f hImage hLocal K).
exact: (@nu_flat_push_integral_flat R h2 n p U V
  hU hV f hImage hLocal K m T hT hK).
Qed.

(** Source for [nu_submanifold_open_push_congruent]: Federer 4.2.26,
    p. 424, the compact flat bound sends a null difference to a
    null difference and thus applies to the chart images on p. 413. *)
Lemma nu_submanifold_open_push_congruent m (T S : CU m)
    (hT : FlatU m T) (hS : FlatU m S) :
  GIFU m T -> GIFU m S -> CongU m T S ->
  CongV m (Push m T hT) (Push m S hS).
Proof.
move=> hTI hSI [K hK0].
have [J hJ] := nu_gif_sub hTI hSI.
pose L := smooth_compact_union K J.
have hKL : smooth_compact_carrier K `<=` smooth_compact_carrier L
  by move=> x hx; left.
have hJL : smooth_compact_carrier J `<=` smooth_compact_carrier L
  by move=> x hx; right.
have hTLS : IF m L (T - S) :=
  @integral_flat_current_compact_monotone R h2 n U hU
    J L hJL m (T - S) hJ.
have hFL : FlatU m (T - S) := nu_flat_if_flat hTLS.
have hL0 := @nu_flat_size_mono R h2 n U hU nu K L
  m (T - S) hKL.
rewrite hK0 in hL0.
have eL : Fnu L m (T - S) = 0%E.
  by apply/eqP; rewrite eq_le hL0 nu_flat_size_nonnegative.
have hL := @norm_open_local_lipschitz_compact R (X n) (X p)
  (NX n) (NX p) (hNX n) (hNX p) U f
  (smooth_compact_carrier L) hU hLocal (smooth_compact_is_compact L)
  (smooth_compact_in_domain L).
have [a hA] := hL.
have hLip : @is_metric_lipschitz R (XT n) (XT p)
    (smooth_compact_carrier L) f by exists a.
pose b := LipschitzConstant.value hLip.
have hB := LipschitzConstant.laws hLip.
have hBound := @federer_4_2_26_pushforward_bound R h2 n p
  U V hU hV f hImage hLocal L nu m
  (T - S) hFL b hTLS hB.
have ePush : Push m (T - S) hFL = Push m T hT - Push m S hS :=
  @nu_flat_push_sub R h2 n p U V hU hV
    f hImage hLocal m T S hT hS hFL.
exists (@current_lipschitz_compact_image R n p U V
  hU f hImage hLocal L).
rewrite ePush eL mule0 in hBound.
by apply/eqP; rewrite eq_le hBound nu_flat_size_nonnegative.
Qed.

End NuSubmanifoldOpenPush.
