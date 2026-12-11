(** Federer (1969), 4.5.9(16), p. 490. A Hausdorff carrier of the
    original variation of a locally rectifiable current is countably
    Hausdorff rectifiable by the local compact models in 4.1.28. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric HilbertFormCompactness SmoothCompactSet InnerNormTopologyAdapters
  CurrentSpaces CurrentSupportGeometry CurrentWholeSupportClosed
  CurrentIntegrationCriterion CurrentFiniteMassRepresentation
  CurrentAmbientVariation CurrentOpenAmbientVariationLaws
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  AdmissibleDeformationRectifiableRestriction
  RectifiableIntegerTangentEquivalence IntegerTangentAmbientMetricGeometry
  BoundaryRectifiabilityLocalReplacement EuclideanLebesgueHaar
  CountableBaseLindelof RectifiableSetUP CountablyMeasureRectifiableOperations
  FiniteHausdorffZeroRectifiability HausdorffMeasure GaussGreenGermRestriction
  SubgraphCoreOpenCutGeometry
  MeasureUP MeasureBasic MeasureAlmostBasic MeasureRestriction MeasureDensityUP
  MeasureDensity
  MeasureDensityNullSets RadonMeasureUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphCoreLevelCarrier.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hInner := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hInner).
Local Notation IT := (inner_metric_space hInner).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hInner)).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C m := (@current_space R h2 n setT hFull m).
Local Notation Rep m :=
  (@is_integration_representable_current R h2 n m setT hFull).
Local Notation H m := (@hausdorff_measure R IT m).
Local Notation hH m := (@hausdorff_measure_is_measure R IT m).
Local Notation gamma m T hT := (@current_ambient_variation R h2 n m T hT).
Local Notation Rect m := (@is_rectifiable_current R h2 n setT hFull m).
Local Notation LR m := (@is_locally_rectifiable_current R h2 n setT hFull m).
Local Notation spt m := (@current_support R h2 n setT hFull m).

(** Source for [subgraph_core_level_carrier_rectifiable]: the use
    of 4.1.28 in the first paragraph of the proof of (16), p. 490.
    The variation on the given Hausdorff carrier is local, so
    countably many compact rectifiable models suffice. *)
Lemma subgraph_core_level_carrier_rectifiable m (T : C m) (hT : Rep m T)
    (B : set IT) :
  LR m T -> gamma m T hT = measure_restrict (H m) B ->
  is_countably_measure_m_rectifiable (H m) m B.
Proof.
case: m T hT => [|k] T hT hLocal eGamma.
- pose K i := @closed_ball_index R n 0 (i%:R).
  pose Bk i := B `&` smooth_compact_carrier (K i).
  have [hMu hRad] := @current_ambient_variation_laws R h2 n 0 T hT.
  have hFinite i : (H 0 (Bk i) < +oo)%E.
    change (measure_restrict (H 0) B (smooth_compact_carrier (K i)) < +oo)%E.
    rewrite -eGamma.
    exact: (radon_compact_finite hRad (smooth_compact_is_compact (K i))).
  have hCover : B `<=` \bigcup_i Bk i.
    move=> x hx.
    have hBound := archi_boundP (inner_norm_nonnegative hInner x).
    exists (Num.bound (NX x)); first exact Logic.I.
    split; first exact hx.
    by rewrite /K /closed_ball_index /= subr0; exact: ltW hBound.
  have hPiece i : @is_countably_measure_m_rectifiable R IT (H 0) 0 (Bk i).
    exact: (@finite_hausdorff_zero_rectifiable R IT (Bk i) (hFinite i)).1.
  have hUnion := @countably_measure_rectifiable_countable_union R IT
    [the choiceType of (nat : Type)] (H 0) 0 setT Bk (hH 0)
    (countableP (@setT nat))
    (fun i _ => hPiece i).
  exact (@countably_measure_rectifiable_subset R IT (H 0) 0 _ B hCover hUnion).
pose m := k.+1.
pose Fam := [set W : set IT | @open IT W /\
  exists Q : C m, Rect m Q /\ W `<=` ~` spt m (T - Q)].
have hCover : (@setT IT) `<=` \bigcup_(W in Fam) W.
  move=> x _; have [Q [hQ hx]] := @hLocal x Logic.I.
  exists (~` spt m (T - Q)); last exact hx.
  split; last by exists Q; split.
  apply: (inner_norm_openP hInner _).2.
  exact: closed_openC (@current_whole_support_closed R h2 n m hFull (T - Q)).
have [Base hBase] := euclidean_countable_open_base R n.
have [F [hFSub [hCount hF]]] := @countable_base_open_subcover IT Base setT
  Fam hBase (fun W hW => hW.1) hCover.
have hPiece W (hW : F W) :
    is_countably_measure_m_rectifiable (H m) m (B `&` W).
  have [hOpen [Q [hQR hQW]]] := hFSub W hW.
  have hQ := current_finite_mass_representation
    (rectifiable_current_is_flat_finite_mass hQR).2.
  have hCompact := rectifiable_current_compact_support hQR.
  have hInt := (@rectifiable_integer_tangent_equivalence R h2 n m
    setT hFull Q (ltn0Sn k) hCompact).1 hQR.
  have [A [g [_ [hAR [_ [_ [_ [_ [eQ _]]]]]]]]] :=
    @integer_tangent_ambient_metric_geometry R h2 n m setT hFull Q
      hCompact hQ hInt.
  pose bad := W `\` A.
  have hBadQ : gamma m Q hQ bad = 0%E.
    rewrite /current_ambient_variation -current_open_ambient_variation_actual
      eQ.
    apply: (@measure_density_null_set R IT (measure_restrict (H m) A) _
      (measure_restrict_is_measure (hH m) A) _ bad).
    - exact: measure_with_density_laws.
    have eEmpty : A `&` bad = set0.
      by apply/seteqP; split=> x; [move=> [hx [_ hNot]]; exact: hNot hx|].
    by rewrite /measure_restrict eEmpty (measure_empty (hH m)).
  have hOpenN := (inner_norm_openP hInner W).1 hOpen.
  have hSame : spt m (T - Q) `<=` ~` W.
    by move=> x hx hX; exact: (hQW x hX) hx.
  have hWT := @subgraph_core_open_cut_measurable R h2 n setT hFull m T hT
    W hOpenN.
  have hWQ := @subgraph_core_open_cut_measurable R h2 n setT hFull m Q hQ
    W hOpenN.
  have hNull : H m ((B `&` W) `\` A) = 0%E.
    have eSet : (B `&` W) `\` A = B `&` bad.
      apply/seteqP; split=> x.
      - by move=> [[hx hw] hn]; exact: conj hx (conj hw hn).
      by move=> [hx [hw hn]]; exact: conj (conj hx hw) hn.
    rewrite eSet -/(measure_restrict (H m) B bad) -eGamma.
    rewrite (@gauss_green_germ_variation R h2 n m W hOpenN T Q hT hQ hSame
      hWT hWQ bad (fun x hx => hx.1)).
    exact hBadQ.
  have [_ [D [hD hAD]]] := hAR.1.
  split; first exact (hH m).
  exists D; split; first exact hD.
  apply: (measure_null_subset (hH m) _ (measure_null_union (hH m) hNull hAD)).
  move=> x [hx hNot].
  case: (pselect (A x)) => hA; [right|left]; by split.
have hSub : B `<=` \bigcup_(W in F) (B `&` W).
  move=> x hx; have [W hW hxW] := hF x Logic.I.
  by exists W; last split.
apply: (@countably_measure_rectifiable_subset R IT (H m) m _ B hSub).
exact: (@countably_measure_rectifiable_countable_union R IT
  [the choiceType of (set IT : Type)] (H m) m F (fun W => B `&` W) (hH m) hCount
  hPiece).
Qed.
End SubgraphCoreLevelCarrier.
