(** Federer (1969), 4.3.11, p. 448: continuity of current images
    for the integral flat gauge of 4.1.24, p. 382. The image
    estimate of 4.2.26, p. 424, applies with zero multiple in
    the decomposition on p. 423. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ereal.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormMetricScaleContinuity NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct SmoothCompactSet
  CurrentSpaces CurrentMassSealed CurrentMassBasic CurrentMassFiniteAlgebra CurrentBoundary
  CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardSealed CurrentLipschitzFlatCoefficient
  CurrentFlatLipschitzPushforwardBoundary CurrentFlatNorm FlatCurrentsUP FlatCurrentSpaces
  RectifiableCurrentApproximationUP RectifiableCurrentBasic RectifiableCurrentAlgebra
  RectifiableCurrentWitnesses RectifiableCurrentPushforward
  LipschitzUP LipschitzBasic
  IntegralCurrentClassesUP IntegralCurrentAlgebra IntegralCurrentInclusions
  IntegralCurrentMonotone IntegralCurrentGroupSpaces IntegralFlatCurrentMetric
  AdditiveSubgroupRepresentationUP LinearSubspaceRepresentationUP IntegralFlatSizeUP AdditiveSizeMetric
  IntegralFlatSizeSealed
  FlatChainsModNuSize FlatChainsModNuGroup FlatChainsModNuCongruence
  FlatChainsModNuPushforward MetricPairDistance SliceIntegralGauge.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceIntegralGaugeMaps.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N k : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable K : smooth_compact_set hNX U.
Local Notation C p := (@current_space R h2 N U hU p).
Local Notation M p := (@CurrentMass.value R h2 N p U hU).
Local Notation IFlat := (@is_integral_flat_current_supported_in R h2 N U hU k K).
Local Notation Gauge := (@slice_integral_gauge R h2 N k U hU K).
Local Notation Nu := (@nu_flat_size R h2 N U hU K 0 k).
Local Notation G := (@integral_flat_current_metric R h2 N k U hU K).
Local Notation inc := (@integral_flat_current_inclusion R h2 N k U hU K).
Local Notation hG := (@integral_flat_current_group_laws R h2 N k U hU K).
Local Notation H := (real_norm_metric_space (@flat_current_norm_is_norm R h2 N k U hU K)).
Local Notation incH := (@flat_current_inclusion R h2 N k U hU K).
Local Notation hH := (@flat_current_space_laws R h2 N k U hU K).

(** Source for [slice_integral_gauge_zero_modulus]: the two
    decomposition families on 4.1.24, p. 382, and 4.2.26, p. 423,
    agree after substituting the zero multiple. *)
Lemma slice_integral_gauge_zero_modulus (T : C k) : IFlat T -> Gauge T = Nu T.
Proof.
move=> hT; rewrite (slice_integral_gauge_value hT).
apply/eqP; rewrite eq_le; apply/andP; split.
- apply: le_ereal_inf_tmp=> _ [A [S [[hA [hS [W [_ hEq]]]] ->]]].
  rewrite mulr0n addr0 in hEq.
  exact: (integral_flat_size_lower (@IntegralFlatSize.laws R h2 N k U hU K T hT) hA hS hEq).
exact: (@nu_flat_size_le_integral_flat R h2 N U hU K 0 k T hT).
Qed.

(** Source for [slice_integral_gauge_pair_change]: the triangle and
    symmetry laws of the integral flat metric of 4.1.24, p. 382. *)
Lemma slice_integral_gauge_pair_change (A B S T : C k) :
  IFlat A -> IFlat B -> IFlat S -> IFlat T ->
  (`|fine (Gauge (A-B))-fine (Gauge (S-T))|%:E <= Gauge (A-S)+Gauge (B-T))%E.
Proof.
move=> hA hB hS hT.
have [a <-] := additive_subgroup_representation_full hG hA.
have [b <-] := additive_subgroup_representation_full hG hB.
have [s <-] := additive_subgroup_representation_full hG hS.
have [t <-] := additive_subgroup_representation_full hG hT.
rewrite !slice_integral_gauge_distance -EFinD lee_fin.
exact: (@metric_pair_distance_change_bound R G a b s t).
Qed.

(** Source for [slice_integral_gauge_real_value]: supporting step for the
    integral flat metric of Federer 4.1.24, p. 382, and the compact flat
    comparison used in 4.3.11, p. 448. *)
Lemma slice_integral_gauge_real_value (T : C k) : (fine (Gauge T))%:E = Gauge T.
Proof. by rewrite /slice_integral_gauge; case: pselect=> h. Qed.

(** Source for [slice_integral_gauge_rectifiable_mass]: take the zero
    filling in the infimum of 4.1.24, p. 382. *)
Lemma slice_integral_gauge_rectifiable_mass (A : C k) :
  @is_rectifiable_current_supported_in R h2 N k U hU K A -> (Gauge A <= M k A)%E.
Proof.
move=> hA.
have hI := rectifiable_current_is_integral_flat_supported hA.
rewrite (slice_integral_gauge_value hI).
have h0 := @rectifiable_current_zero R h2 N k.+1 U hU K.
have hEq : A = A + @current_boundary R h2 N k U hU 0.
  by rewrite (lin0 (hom_linear (@current_boundary R h2 N k U hU))) addr0.
have h := integral_flat_size_lower (@IntegralFlatSize.laws R h2 N k U hU K A hI) hA h0 hEq.
by rewrite current_mass_zero adde0 in h.
Qed.

(** Source for [slice_integral_flat_inclusion_map]: use the inclusion
    of integral flat chains in flat currents in 4.1.24, p. 381. *)
Definition slice_integral_flat_inclusion_map (z : G) : H :=
  projT1 (cid (subspace_representation_full hH
    (integral_flat_current_is_flat_supported (additive_subgroup_representation_member hG z)))).

(** Source for [slice_integral_flat_inclusion_mapE]: supporting step for the
    integral flat metric of Federer 4.1.24, p. 382, and the compact flat
    comparison used in 4.3.11, p. 448. *)
Lemma slice_integral_flat_inclusion_mapE (z : G) :
  incH (slice_integral_flat_inclusion_map z) = inc z.
Proof.
exact (projT2 (cid (subspace_representation_full hH
  (integral_flat_current_is_flat_supported (additive_subgroup_representation_member hG z))))).
Qed.

(** Source for [slice_integral_flat_inclusion_map_injective]: supporting step
    for the integral flat metric of Federer 4.1.24, p. 382, and the compact
    flat comparison used in 4.3.11, p. 448. *)
Lemma slice_integral_flat_inclusion_map_injective : injective slice_integral_flat_inclusion_map.
Proof.
move=> z w hz.
apply: (additive_subgroup_representation_injective hG).
by rewrite -!(slice_integral_flat_inclusion_mapE _) hz.
Qed.

(** Source for [slice_integral_flat_inclusion_map_lipschitz]: compare
    the admissible pairs in 4.1.24, p. 382, with the flat infimum in
    4.1.12, p. 367. *)
Lemma slice_integral_flat_inclusion_map_lipschitz z w :
  mdist (slice_integral_flat_inclusion_map z) (slice_integral_flat_inclusion_map w) <= mdist z w.
Proof.
have hx := @slice_integral_gauge_ordinary_bound R h2 N k U hU K z w.
rewrite real_norm_metric_distanceE -lee_fin -flat_current_norm_value.
by rewrite (linB (hom_linear incH)) !slice_integral_flat_inclusion_mapE.
Qed.

(** Source for [slice_integral_flat_inclusion_map_continuous]: supporting step
    for the integral flat metric of Federer 4.1.24, p. 382, and the compact
    flat comparison used in 4.3.11, p. 448. *)
Lemma slice_integral_flat_inclusion_map_continuous : continuous slice_integral_flat_inclusion_map.
Proof.
apply: (@metric_fixed_lipschitz_continuous R G H slice_integral_flat_inclusion_map 1 ler01)=> z w.
by rewrite mul1r; exact: slice_integral_flat_inclusion_map_lipschitz.
Qed.

(** Source for [slice_integral_flat_subtract_continuous]: the
    additive metric of 4.1.24, p. 382, and its triangle inequality. *)
Lemma slice_integral_flat_subtract_continuous :
  continuous (fun p : G*G => (p.1-p.2 : G)).
Proof.
pose F := @integral_flat_current_size R h2 N k U hU K.
pose hF := @integral_flat_current_size_is_additive_size R h2 N k U hU K.
have hDist (a b x y : G) : mdist (a-b : G) (x-y : G) <= mdist a x + mdist b y.
  change (F ((a-b)-(x-y)) <= F (a-x)+F (b-y)).
  have e : (a-b)-(x-y) = (a-x)+(y-b) by rewrite opprB [y-x]addrC addrACA [-b+y]addrC.
  have e' : F (y-b) = F (b-y).
    have eB : y-b = -(b-y) by rewrite opprB.
    exact: (eq_trans (congr1 F eB) (additive_size_opposite hF (b-y))).
  have h := @additive_size_triangle R
    (@integral_flat_current_group R h2 N k U hU K) F hF (a-x) (y-b).
  rewrite e' in h.
  by rewrite e.
move=> [a b] V hV.
have [e he hBall] := (metricType_numDomainType.nbhs_mdistP (a-b : G) V).1 hV.
have he2 : 0 < e/2 by rewrite divr_gt0 // ltr0n.
exists ([set x : G | mdist a x < e/2], [set y : G | mdist b y < e/2]).
- split.
  + apply: (metricType_numDomainType.nbhs_mdistP a _).2; by exists (e/2).
  apply: (metricType_numDomainType.nbhs_mdistP b _).2; by exists (e/2).
move=> [x y] [hx hy]; apply: hBall.
apply: le_lt_trans (hDist a b x y) _.
by have h := ltrD hx hy; rewrite -splitr in h.
Qed.

(** Source for [slice_integral_flat_size_zero_modulus]: supporting step for
    the integral flat metric of Federer 4.1.24, p. 382, and the compact flat
    comparison used in 4.3.11, p. 448. *)
Lemma slice_integral_flat_size_zero_modulus (z : G) :
  @integral_flat_current_size R h2 N k U hU K z =
  @nu_flat_group_size R h2 N U hU K 0 k z.
Proof.
apply: EFin_inj.
rewrite (@nu_flat_group_size_fineK R h2 N U hU K 0 k z).
pose hz := additive_subgroup_representation_member hG z.
have hSize : Gauge (inc z) = (@integral_flat_current_size R h2 N k U hU K z)%:E :=
  @slice_integral_gauge_value R h2 N k U hU K (inc z) hz.
exact: (eq_trans (esym hSize) (slice_integral_gauge_zero_modulus hz)).
Qed.
End SliceIntegralGaugeMaps.

Section SliceIntegralGaugeInclusion.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N k : nat.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables K J : smooth_compact_set hNX U.
Hypothesis hKJ : smooth_compact_carrier K `<=` smooth_compact_carrier J.
Local Notation G := (@integral_flat_current_metric R h2 N k U hU K).
Local Notation inc := (@integral_flat_current_inclusion R h2 N k U hU K).
Local Notation hG := (@integral_flat_current_group_laws R h2 N k U hU K).
Local Notation GJ := (@integral_flat_current_metric R h2 N k U hU J).
Local Notation incJ := (@integral_flat_current_inclusion R h2 N k U hU J).
Local Notation hJ := (@integral_flat_current_group_laws R h2 N k U hU J).

(** Source for [slice_integral_flat_compact_inclusion]: enlarging the
    index in the defining infimum of 4.1.24, pp. 380–382. *)
Definition slice_integral_flat_compact_inclusion (z : G) : GJ :=
  projT1 (cid (additive_subgroup_representation_full hJ
    (integral_flat_current_compact_monotone hKJ (additive_subgroup_representation_member hG z)))).

(** Source for [slice_integral_flat_compact_inclusionE]: supporting step for
    the integral flat metric of Federer 4.1.24, p. 382, and the compact flat
    comparison used in 4.3.11, p. 448. *)
Lemma slice_integral_flat_compact_inclusionE z :
  incJ (slice_integral_flat_compact_inclusion z) = inc z.
Proof.
exact (projT2 (cid (additive_subgroup_representation_full hJ
  (integral_flat_current_compact_monotone hKJ (additive_subgroup_representation_member hG z))))).
Qed.

(** Source for [slice_integral_flat_compact_inclusion_continuous]: supporting
    step for the integral flat metric of Federer 4.1.24, p. 382, and the
    compact flat comparison used in 4.3.11, p. 448. *)
Lemma slice_integral_flat_compact_inclusion_continuous : continuous slice_integral_flat_compact_inclusion.
Proof.
apply: (@metric_fixed_lipschitz_continuous R G GJ slice_integral_flat_compact_inclusion 1 ler01)=> z w.
rewrite mul1r -lee_fin -!slice_integral_gauge_distance !slice_integral_flat_compact_inclusionE.
have hD := integral_flat_current_subtract_supported
  (additive_subgroup_representation_member hG z) (additive_subgroup_representation_member hG w).
rewrite (@slice_integral_gauge_zero_modulus R h2 N k U hU J _
  (integral_flat_current_compact_monotone hKJ hD)) (slice_integral_gauge_zero_modulus hD).
exact: (@nu_flat_size_mono R h2 N U hU 0 K J k _ hKJ).
Qed.
End SliceIntegralGaugeInclusion.

Section SliceIntegralGaugeImage.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N d k : nat.
Local Notation X p := (R_n R p).
Local Notation NX p := (inner_norm (@euclidean_inner_productP R p)).
Local Notation hNX p := (inner_norm_real_norm (@euclidean_inner_productP R p)).
Local Notation M p := (real_norm_metric_space (hNX p)).
Variables (U : set (X N)) (Z : set (X d)).
Hypothesis hU : forall x, U x -> norm_domain_interior (NX N) U x.
Hypothesis hZ : forall z, Z z -> norm_domain_interior (NX d) Z z.
Variable J : smooth_compact_set (hNX d) Z.
Variable g : X d -> X N.
Hypothesis hImage : forall z, Z z -> U (g z).
Hypothesis hg : @is_locally_metric_lipschitz R (M d) (M N) Z g.
Variable L : R.
Hypothesis hLeast : @is_least_metric_lipschitz_constant R (M d) (M N)
  (smooth_compact_carrier J) g L.
Local Notation G := (@integral_flat_current_metric R h2 d k Z hZ J).
Local Notation Jg := (@current_lipschitz_compact_image R d N Z U hZ g hImage hg J).
Local Notation H := (@integral_flat_current_metric R h2 N k U hU Jg).
Local Notation push := (@nu_flat_push_carrier R h2 d N Z U hZ hU g hImage hg J k).

(** Source for [slice_integral_flat_push_continuous]: apply the
    pushforward estimate of 4.2.26, p. 424, to the common zero-multiple
    decomposition. *)
Lemma slice_integral_flat_push_continuous : continuous (push : G -> H).
Proof.
have hL := (least_metric_lipschitz_bound hLeast).1.
apply: (@metric_fixed_lipschitz_continuous R G H push (current_lipschitz_flat_coefficient k L)
  (current_lipschitz_flat_coefficient_nonnegative k hL))=> z w.
change (@integral_flat_current_size R h2 N k U hU Jg (push z-push w) <=
  current_lipschitz_flat_coefficient k L * @integral_flat_current_size R h2 d k Z hZ J (z-w)).
rewrite -(@nu_flat_push_carrier_additive R h2 d N Z U hZ hU g hImage hg J k z w).
rewrite !slice_integral_flat_size_zero_modulus.
exact: (@nu_flat_push_carrier_bound R h2 d N Z U hZ hU g hImage hg J 0 k L hLeast (z-w)).
Qed.

(** Source for [slice_integral_current_push_supported]: apply the
    rectifiable image property of 4.1.24, p. 380, to the current and
    its boundary, which commutes with the image by 4.1.14, p. 371. *)
Lemma slice_integral_current_push_supported
    (T : @current_space R h2 d Z hZ k) (hT : @is_flat_current R h2 d k Z hZ T) :
  @is_integral_current_supported_in R h2 d Z hZ k J T ->
  @is_integral_current_supported_in R h2 N U hU k Jg
    (@CurrentFlatLipschitzPushforward.value R h2 d N k Z U hZ hU g hImage hg T hT).
Proof.
case: k T hT=> [|p] T hT hI; first exact: rectifiable_current_lipschitz_pushforward hI.
split; first exact: rectifiable_current_lipschitz_pushforward hI.1.
have hB := rectifiable_current_flat_supported hI.2.
have hBF : @is_flat_current R h2 d p Z hZ (@current_boundary R h2 d p Z hZ T) := ex_intro _ J hB.
rewrite (@current_flat_lipschitz_pushforward_boundary R h2 d N p Z U hZ hU
  g hImage hg T hT hBF).
exact: rectifiable_current_lipschitz_pushforward hI.2.
Qed.
End SliceIntegralGaugeImage.
