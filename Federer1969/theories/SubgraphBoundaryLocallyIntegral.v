(** Federer (1969), 4.5.9(4), pp. 482 and 488. Once the actual signed
    subgraph boundary is representable by integration, its bounded
    characteristic germs allow the use of 4.2.27. The cycle identity
    and local restriction by almost every ball give integral germs. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormBoundedLinearTopology InnerNorm
  HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms AlternatingZero
  SmoothCompactSet
  MetricClosedBalls EuclideanNormClosedBalls EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureFiniteClosure
  TopologicalBorel TopologicalGroupUP CurrentSpaces CurrentBoundary
  CurrentBoundarySupport
  CurrentDegreeTransport CurrentIntegrationCriterion CurrentSupportGeometry
  CurrentCoefficientNorms
  CurrentSupportAgreement CurrentSupportLinearUnion CurrentGermLocalGroup
  CurrentOpenRestriction CurrentOpenRestrictionIdentity
  OpenEuclideanCharacteristicCurrent
  EuclideanCharacteristicLocalNullAgreement BoundedCharacteristicRectifiable
  CurrentFiniteMassRepresentation CurrentSlicesUP CurrentMeasurableRestriction
  CurrentSliceCutoff CurrentSliceCutoffIntegral CurrentContraction
  CurrentContractionSupport CurrentRepresentableSmoothProducts
  CurrentRepresentableDegreeTransport CurrentRepresentableLinear
  CurrentScalarBoundaryContraction SmoothCurrentExteriorDerivative
  SmoothFunctionSupport NormalCurrentsUP RectifiableCurrentBasic
  RectifiableCurrentApproximationUP RectifiableCurrentWitnesses
  IntegralCurrentClassesUP IntegralCurrentMonotone IntegralCurrentUnionGroups
  BoundaryRectifiabilityLocalReplacement FlatChainLocalisation
  FlatChainLocalisationOpen FlatChainLocalisationTransfer
  FlatChainApproximationDecomposition AdmissibleDeformationUP
  AdmissibleDeformationRectifiableIndex NormalTopSlabForm
  SubgraphCurrentHead SubgraphCurrentRegionBorel SubgraphCurrentBoundary
  SubgraphBoundaryCycle.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphCycleIntegralGerm.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C m := (@current_space R h2 n U hU m).
Local Notation repr m := (@is_integration_representable_current R h2 n m U hU).
Local Notation spt m := (@current_support R h2 n U hU m).
Local Notation rect m := (@is_rectifiable_current R h2 n U hU m).
Local Notation integral m := (@is_integral_current R h2 n U hU m).
Local Notation bd m := (@current_boundary R h2 n m U hU).
Local Notation P k m := (@current_contraction R h2 n k m U hU).

(** Source for [subgraph_rectifiable_cycle_integral_germ]: Federer
    4.5.9(4), p. 488, supporting the passage from a rectifiable germ of
    the boundary cycle to an integral germ. Use the cutoff and
    almost-everywhere ball restriction of 4.2.27, p. 432, and the
    integral boundary criterion of 4.2.16(3), p. 413. *)
Local Lemma subgraph_rectifiable_cycle_integral_germ j (S Q : C j.+1) a :
  U a -> bd j S = 0 -> rect j.+1 Q -> ~ spt j.+1 (S - Q) a ->
  exists Z : C j.+1, integral j.+1 Z /\ ~ spt j.+1 (S - Z) a.
Proof.
move=> ha hCycle hQ hOutside.
have [rho [hRho hBall]] := @flat_chain_localisation_open_ball_complement
  R h2 n U hU j.+1 (S - Q) a ha hOutside.
have hBdBall x : NX (x - a) < rho -> ~ spt j (bd j Q) x.
  move=> hx hSupp; apply: (hBall x hx).
  apply: (@current_boundary_support_subset R h2 n j U hU (S - Q)).
  have e : bd j (S - Q) = - bd j Q.
    rewrite linearB.
    change (bd j S - bd j Q = - bd j Q).
    by rewrite hCycle sub0r.
  rewrite e.
  have e' : bd j Q = (-1 : R) *: (- bd j Q) + 0.
    by rewrite scaleN1r opprK addr0.
  move: hSupp; rewrite {1}e'=> hSupp.
  have [h | h] := @current_support_linear_union R h2 n j U hU
    (-1) (- bd j Q) 0 x hSupp; first exact: h.
  exact: False_rect _ (@current_zero_has_empty_support R h2 n j U hU x h).
have [hw hw1] := @flat_chain_localisation_weight_admissible R n a rho.
pose w := @flat_chain_localisation_weight R n a rho.
pose hc := @admissible_weight_continuous R n w hw.
have hQuarter : rho / 4 < rho / 2 by lra.
have hSmall x : spt j (bd j Q) x -> w x < rho / 4.
  move=> hx.
  have hFar : rho <= NX (x - a).
    by rewrite leNgt; apply/negP=> h; exact: hBdBall x h hx.
  have -> : w x = 0.
    by rewrite /w /flat_chain_localisation_weight max_l //; lra.
  lra.
have [alpha [c [d [hc0 [hcd [hda [hSupp [hOne hDer]]]]]]]] :=
  @current_slice_cutoff_alpha_exists R h2 n U hU w hc
    (spt j (bd j Q)) (rho / 4) (rho / 2) hQuarter hSmall.
have hDisj x : spt j (bd j Q) x ->
    ~ smooth_function_support hNX U
        (@current_smooth_value R h2 n U hU 0%N) alpha x.
  move=> hx hs; have hLower : c <= w x := hSupp x hs.
  have := hSmall x hx; lra.
have hVan := @current_slice_contraction_disjoint_coefficient_support
  R h2 n U hU 0%N j alpha (bd j Q) hDisj.
have [K hK] := hQ.
have hRep : repr j.+1 Q :=
  current_finite_mass_representation (rectifiable_current_finite_mass hK).
pose N := P 0%N j.+1 alpha Q.
have hN : @is_normal_current R h2 n U hU j.+1 N.
  split.
  - split; first exact: (@current_contraction_represented
      R h2 n 0%N j.+1 U hU alpha Q hRep).
    change (repr j (bd j N)).
    rewrite /N current_scalar_boundary_contraction hVan sub0r.
    have hDerRep := @current_contraction_represented R h2 n 1%N j U hU
      (@smooth_current_exterior_derivative R h2 n 0%N U hU alpha)
      _ (@represented_current_degree_transport R h2 n U hU (0 + j).+1
        (1 + j) (esym (addSn 0 j)) Q hRep).
    have hNeg := @represented_current_difference R h2 n j U hU 0 _
      (@represented_current_zero R h2 n j U hU) hDerRep.
    by rewrite sub0r in hNeg.
  - apply: (@current_support_compact_bound R h2 n j.+1 U hU K).
    apply: subset_trans (@current_contraction_support_subset
      R h2 n 0%N j.+1 U hU alpha Q) _.
    exact: rectifiable_current_support hK.
have hAE := @flat_chain_localisation_open_superlevel_normal_ae
  R h2 n U hU w hw j N hN.
have hHalf : rho / 2 < rho by lra.
have [s [hs1 hs2 hNs]] := flat_chain_approximation_ae_point hAE hHalf.
have hs0 : 0 <= s by lra.
pose O := [set x : XT | s < w x].
have hO : open O :=
  (@continuousP XT (real_line_metric R) _).1 hc _ (@open_gt R s).
have hA := @current_slice_strict_superlevel_measurable R h2 n U hU w
  hc j.+1 Q hRep s.
pose Z := @current_measurable_restriction R h2 n j.+1 U hU Q hRep _ hA.
have hAgree := @current_slice_cutoff_restriction_agreement R h2 n j U hU
  w hc Q hRep alpha hN.1.1 (rho / 2) s (ltW hs1) hOne
  (@current_slice_strict_superlevel_measurable R h2 n U hU w hc j.+1 N
    hN.1.1 s) hA.
have hZN : @is_normal_current R h2 n U hU j.+1 Z.
  rewrite /Z -hAgree.
  exact: hNs.
have hZR : rect j.+1 Z :=
  @rectifiable_current_open_restriction R h2 n U hU j.+1 Q hRep O hO hA hQ.
have hZBd := @flat_chain_localisation_open_boundary_rectifiable
  R h2 n U hU j Z hZN hZR.
exists Z; split.
- have [KZ hKZ] := hZR.
  have [L hL] := hZBd.
  pose J := smooth_compact_union KZ L.
  have hKJ : smooth_compact_carrier KZ `<=` smooth_compact_carrier J.
    by move=> x hx; left.
  have hLJ : smooth_compact_carrier L `<=` smooth_compact_carrier J.
    by move=> x hx; right.
  exists J; split.
  + exact: (@rectifiable_current_compact_monotone
      R h2 n U hU KZ J hKJ j.+1 Z hKZ).
  + exact: (@rectifiable_current_compact_monotone
      R h2 n U hU L J hLJ j (bd j Z) hL).
- have haO : O a.
    apply: (@flat_chain_localisation_weight_gt R n a rho s a hs0).2.
    rewrite subrr (real_seminorm_zero hNX.1); lra.
  have hOutside' : ~ spt j.+1 (Q - Z) a.
    move=> hSpt.
    have hQS : spt j.+1 (Q - Z) `<=` U `&` ~` O.
      apply: (@current_support_difference_agreement R h2 n j.+1 U hU Q Z O hO).
      move=> phi hPhi; symmetry.
      apply: current_measurable_restriction_test_inside=> z hz.
      exact: hPhi _ hz.
    exact: (hQS a hSpt).2 haO.
  move=> hSpt.
  have e : S - Z = (1 : R) *: (S - Q) + (Q - Z).
    by rewrite scale1r addrA subrK.
  rewrite e in hSpt.
  have [h | h] := @current_support_linear_union R h2 n j.+1 U hU 1
    (S - Q) (Q - Z) a hSpt;
    [exact: hOutside h | exact: hOutside' h].
Qed.
End SubgraphCycleIntegralGerm.

Section SubgraphBoundaryLocallyIntegral.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation N := (n + 1)%N.
Local Notation X := (R_n R N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C m := (@current_space R h2 N setT hU m).
Local Notation spt m := (@current_support R h2 N setT hU m).
Local Notation rect m := (@is_rectifiable_current R h2 N setT hU m).
Local Notation iflat m := (@is_integral_flat_current R h2 N setT hU m).
Local Notation bd m := (@current_boundary R h2 N m setT hU).
Local Notation Leb := (@euclidean_lebesgue_measure R N).
Local Notation char A hA := (@subgraph_current_characteristic R h2 n A hA).
Local Notation tr := (@current_degree_transport R h2 N setT hU N n.+1
  (addn1 n)).
Variable f : R_n R n -> R.
Local Notation S := (@subgraph_current_boundary R h2 n f).

(** Source for [subgraph_boundary_flat_germ]: Federer 4.5.9(4), p. 488,
    supporting the application of 4.2.27. The characteristic current of
    the measurable subgraph truncated by a closed ball is rectifiable by
    4.1.28, p. 386. Its signed boundary is integral flat and agrees with
    the subgraph boundary near the ball centre. *)
Local Lemma subgraph_boundary_flat_germ a :
  exists Q : C n, iflat n Q /\ ~ spt n (S - Q) a.
Proof.
pose G := @subgraph_current_region R n f.
have hG : measure_measurable Leb G := (subgraph_current_region_measurable f).1.
pose K := @closed_ball_index R N a 1.
pose L := @closed_ball_index R N a 2.
pose A := G `&` smooth_compact_carrier K.
have hA : measure_measurable Leb A.
  apply: (@measure_measurable_intersection R X Leb
    (euclidean_lebesgue_is_measure R N) G (smooth_compact_carrier K) hG).
  apply: (@euclidean_distribution_measure_borel R N).
  rewrite /K /= -euclidean_norm_closed_ballE.
  apply: closed_borel_set.
  exact: (@metric_closed_ball_closed R XT a 1).
have hKL x : smooth_compact_carrier K x ->
    norm_domain_interior NX (smooth_compact_carrier L) x.
  move=> hx.
  have hx' : NX (x - a) < 2 by have : NX (x - a) <= 1 := hx; lra.
  have [r [hr hR]] := @norm_open_ball_domain_interior R X NX hNX
    a 2 x hx'.
  exists r; split=> // v hv.
  exact: ltW (hR v hv).
have hKrect : @is_rectifiable_current_supported_in R h2 N N setT hU L
    (char A hA).
  have h := @bounded_characteristic_rectifiable_neighbourhood R h2 N setT hU
    K L hKL A hA (fun x hx => hx.2).
  move: h; rewrite /subgraph_current_characteristic
    /subgraph_current_characteristic_cast.
  generalize (Prop_irrelevance hFull hU).
  generalize hU.
  move=> h e; case: h / e.
  by rewrite /open_euclidean_characteristic_current
    current_open_restriction_identity.
have hTrRect : @is_rectifiable_current_supported_in R h2 N n.+1
    setT hU L (tr (char A hA)).
  generalize (addn1 n).
  generalize n.+1.
  by move=> m e; case: m / e.
pose B := bd n (tr (char A hA)).
have hB : iflat n B.
  exists L, 0, (tr (char A hA)); split.
  - exact: rectifiable_current_zero.
  - by split; first exact: hTrRect; rewrite add0r.
have hSigned : iflat n ((-1) ^+ n *: B).
  rewrite -signr_odd.
  case: (odd n); last by rewrite expr0 scale1r.
  rewrite expr1 scaleN1r.
  exact: (@TopologicalGroupUP.subgroup_inv (C n) (fun T Q => T + Q)
    (fun T => - T) 0 (iflat n) (@integral_flat_current_union_subgroup
      R h2 N n setT hU) B hB).
exists ((-1) ^+ n *: B); split; first exact: hSigned.
pose W := [set x : XT | NX (x - a) < 1].
have hW : open W.
  rewrite openE=> x hx.
  apply: (@norm_domain_interior_neighbourhood R X NX hNX W x).1.
  exact: (@norm_open_ball_domain_interior R X NX hNX a 1 x hx).
have hWa : W a by rewrite /W /= subrr (real_seminorm_zero hNX.1) ltr01.
have hDiff : ~ spt N (char G hG - char A hA) a.
  have hBound : spt N (char G hG - char A hA) `<=` setT `&` ~` W.
    apply: (@current_support_difference_agreement R h2 N N setT hU
      (char G hG) (char A hA) W hW).
    move=> phi hPhi.
    move: phi hPhi; rewrite /subgraph_current_characteristic
      /subgraph_current_characteristic_cast.
    generalize (Prop_irrelevance hFull hU).
    generalize hU.
    move=> h e; case: h / e=> phi hPhi.
    apply: (@euclidean_characteristic_current_local_null_agreement
      R h2 N G A W set0 hG hA).
    - exact: measure_empty (euclidean_lebesgue_is_measure R N).
    - move=> x hx _; split; last by move=> [].
      by move=> hxG; split=> //; exact: ltW hx.
    - exact: hPhi.
  by move=> hSpt; exact: (hBound a hSpt).2 hWa.
have hTrDiff : ~ spt n.+1 (tr (char G hG - char A hA)) a.
  move: hDiff.
  generalize (addn1 n).
  generalize n.+1.
  by move=> m e; case: m / e.
have hBdDiff := @current_boundary_support_subset R h2 N n setT hU
  (tr (char G hG - char A hA)).
have eS : S - (-1) ^+ n *: B =
    (-1) ^+ n *: bd n (tr (char G hG - char A hA)).
  rewrite /subgraph_current_boundary /subgraph_current_region_current /B.
  have eTr : tr (char G hG - char A hA) = tr (char G hG) - tr (char A hA).
    by rewrite linearB.
  have eBd : bd n (tr (char G hG) - tr (char A hA)) =
      bd n (tr (char G hG)) - bd n (tr (char A hA)).
    by rewrite linearB.
  rewrite eTr eBd scalerBr.
  by rewrite (Prop_irrelevance (subgraph_current_region_measurable f).1 hG).
rewrite eS=> hSpt.
have hUnion := @current_support_linear_union R h2 N n setT hU
  ((-1) ^+ n) (bd n (tr (char G hG - char A hA))) 0.
rewrite addr0 in hUnion.
have [hx | hx] := hUnion a hSpt.
- exact: hTrDiff (hBdDiff a hx).
- exact: (@current_zero_has_empty_support R h2 N n setT hU a hx).
Qed.

(** Source for [subgraph_boundary_locally_rectifiable]: Federer
    4.5.9(4), p. 488, the application of 4.2.27 after the signed
    subgraph boundary is known to be representable by integration. *)
Lemma subgraph_boundary_locally_rectifiable :
  @is_integration_representable_current R h2 N n setT hU S ->
  @is_locally_rectifiable_current R h2 N setT hU n S.
Proof.
move=> hS a ha.
have [Q [hQ hGerm]] := subgraph_boundary_flat_germ a.
have hReverse : ~ spt n (Q - S) a.
  rewrite -opprB.
  move=> hSupp.
  have hUnion := @current_support_linear_union R h2 N n setT hU
    (-1) (S - Q) 0.
  rewrite scaleN1r addr0 in hUnion.
  have [h | h] := hUnion a hSupp; first exact: hGerm h.
  exact: (@current_zero_has_empty_support R h2 N n setT hU a h).
have [r [hr [Z [hZ hBall]]]] := @flat_chain_localisation_open R h2 N setT hU
  n Q S a hQ hS ha hReverse.
exists Z; split; first exact: hZ.
have hQZ : ~ spt n (Q - Z) a.
  move=> hSupp; have := hBall a hSupp.
  by rewrite subrr (real_seminorm_zero hNX.1); lra.
have e : S - Z = (1 : R) *: (S - Q) + (Q - Z).
  by rewrite scale1r addrA subrK.
rewrite e=> hSpt.
have [h | h] := @current_support_linear_union R h2 N n setT hU
  1 (S - Q) (Q - Z) a hSpt;
  [exact: hGerm h | exact: hQZ h].
Qed.
End SubgraphBoundaryLocallyIntegral.

(** Source for [subgraph_boundary_locally_integral]: Federer
    4.5.9(4), p. 488, conditional on the integration representability
    established there with (11). The positive-dimensional boundary is
    a cycle by 4.1.7, p. 356. In degree zero the rectifiable and integral
    classes coincide by their definitions in 4.1.24, p. 381. *)
Theorem subgraph_boundary_locally_integral (R : realType)
    (h2 : (1 + 1 : R) != 0) n (f : R_n R n -> R) :
  @is_integration_representable_current R h2 (n + 1) n setT
    (@normal_top_whole_interior R n) (@subgraph_current_boundary R h2 n f) ->
  @is_locally_integral_current R h2 (n + 1) setT
    (@normal_top_whole_interior R n) n (@subgraph_current_boundary R h2 n f).
Proof.
case: n f=> [|j] f hS a ha.
- exact: (@subgraph_boundary_locally_rectifiable R h2 0 f hS a ha).
- have [Q [hQ hOutside]] := @subgraph_boundary_locally_rectifiable R h2
    j.+1 f hS a ha.
  exact: (subgraph_rectifiable_cycle_integral_germ ha
    (@subgraph_boundary_cycle R h2 j f) hQ hOutside).
Qed.
