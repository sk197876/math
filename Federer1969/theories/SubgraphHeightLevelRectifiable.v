(** Federer (1969), 4.5.9 (12), p. 489. The boundary of a
    measurable superlevel's characteristic current is locally
    rectifiable when represented by integration. This is the local
    integral-flat implication of 4.2.27, p. 432. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm InnerMetric
  NormDifferentialUP NormOpenDomainLaws NormBoundedLinearTopology
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLebesgueDimensions EuclideanCompactLebesgueData
  MeasureUP MeasureBasic MeasureFiniteClosure
  CurrentSpaces CurrentBoundary CurrentBoundaryOpenAgreement
  CurrentSupportGeometry CurrentSupportNegate CurrentSupportLinearUnion
  CurrentIntegrationCriterion
  SmoothCompactSet FlatCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentLocalClasses RectifiableCurrentBasic
  RectifiableCurrentWitnesses
  OpenEuclideanCharacteristicCurrent OpenEuclideanCharacteristicFull
  EuclideanCharacteristicLocalNullAgreement BoundedCharacteristicRectifiable
  BoundaryRectifiabilityLocalReplacement FlatChainLocalisationOpen.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CharacteristicBoundaryRectifiable.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation hFull := (fun x (_ : True) =>
  @norm_full_domain_interior R X NX x).
Hypothesis hU : forall x : X, setT x -> norm_domain_interior NX setT x.
Local Notation C m := (@current_space R h2 n setT hU m).
Local Notation char B hB := (@open_euclidean_characteristic_current
  R h2 n setT hU B hB).
Local Notation bd := (@current_boundary R h2 n d setT hU).
Local Notation spt := (@current_support R h2 n setT hU d).
Local Notation iflat := (@is_integral_flat_current R h2 n setT hU d).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).

Variable A : set X.
Hypothesis hA : measure_measurable Leb A.
Local Notation S := (bd (char A hA)).

(** Source for [characteristic_boundary_integral_flat_germ]: the
    signed superlevel boundary in Federer 4.5.9(12), p. 489, agrees
    near each point with the boundary of a compact rectifiable
    characteristic current by 4.1.28, p. 386. *)
Local Lemma characteristic_boundary_integral_flat_germ (a : X) :
  exists Q : C d, iflat Q /\ ~ spt (S - Q) a.
Proof.
pose K := @closed_ball_index R n a 1.
pose L := @closed_ball_index R n a 2.
pose B := A `&` smooth_compact_carrier K.
have hB : measure_measurable Leb B.
  exact: (@measure_measurable_intersection R X Leb hLeb A
    (smooth_compact_carrier K) hA
    (@euclidean_smooth_compact_lebesgue_measurable R n setT K)).
have hKL x : smooth_compact_carrier K x ->
    norm_domain_interior NX (smooth_compact_carrier L) x.
  move=> hx.
  have hx' : NX (x - a) < 2 by have : NX (x - a) <= 1 := hx; lra.
  have [r [hr hR]] := @norm_open_ball_domain_interior R X NX hNX
    a 2 x hx'.
  exists r; split=> // v hv.
  exact: ltW (hR v hv).
have hRect := @bounded_characteristic_rectifiable_neighbourhood R h2 n
  setT hU K L hKL B hB (fun _ hx => hx.2).
pose Q := bd (char B hB).
exists Q; split.
- exists L, 0, (char B hB); split.
  + exact: rectifiable_current_zero.
  + by split; first exact: hRect; rewrite add0r.
pose W := [set x : XT | NX (x - a) < 1].
have hW : open W.
  rewrite openE=> x hx.
  apply: (@norm_domain_interior_neighbourhood R X NX hNX W x).1.
  exact: (@norm_open_ball_domain_interior R X NX hNX a 1 x hx).
have hWa : W a by rewrite /W /= subrr (real_seminorm_zero hNX.1) ltr01.
have hS := @current_boundary_open_agreement R h2 n d setT hU
  (char A hA) (char B hB) W hW.
have hAgree : forall phi : @current_test_space R h2 n setT hU n,
    @current_test_support R h2 n n setT hU phi `<=` W ->
    @current_value R h2 n setT hU n (char A hA) phi =
    @current_value R h2 n setT hU n (char B hB) phi.
  move=> phi hPhi.
  move: phi hPhi.
  generalize (Prop_irrelevance hFull hU).
  generalize hU.
  move=> h e; case: h / e=> phi hPhi.
  rewrite !open_euclidean_characteristic_current_full.
  apply: (@euclidean_characteristic_current_local_null_agreement
    R h2 n A B W set0 hA hB).
  - exact: measure_empty hLeb.
  - move=> x hx _; split; last by move=> [].
    by move=> hxA; split=> //; exact: ltW hx.
  - exact: hPhi.
by move=> hx; exact: (hS hAgree a hx).2 hWa.
Qed.

(** Source for [characteristic_boundary_locally_rectifiable]:
    apply the local form of Federer 4.2.27, p. 432, to the actual
    representable superlevel boundary of Federer 4.5.9(12), p. 489. *)
Lemma characteristic_boundary_locally_rectifiable :
  @is_integration_representable_current R h2 n d setT hU S ->
  @is_locally_rectifiable_current R h2 n setT hU d S.
Proof.
move=> hS a ha.
have [Q [hQ hGerm]] := characteristic_boundary_integral_flat_germ a.
have hReverse : ~ spt (Q - S) a.
  by rewrite -opprB current_support_negate.
have [r [hr [Z [hZ hBall]]]] := @flat_chain_localisation_open R h2 n
  setT hU d Q S a hQ hS ha hReverse.
exists Z; split; first exact: hZ.
have hQZ : ~ spt (Q - Z) a.
  move=> hSupp; have := hBall a hSupp.
  by rewrite subrr (real_seminorm_zero hNX.1); lra.
have e : S - Z = (1 : R) *: (S - Q) + (Q - Z).
  by rewrite scale1r addrA subrK.
rewrite e=> hSpt.
have [hx | hx] := @current_support_linear_union R h2 n d setT hU
  1 (S - Q) (Q - Z) a hSpt.
- exact: hGerm hx.
- exact: hQZ hx.
Qed.
End CharacteristicBoundaryRectifiable.
