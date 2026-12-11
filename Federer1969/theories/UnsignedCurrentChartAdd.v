(** Federer (1969), 4.1.28(3), p. 385:
    finite unsigned cube charts are combined in the
    same R^m after translating compact parameter sets
    apart. The original image is the sum by
    disjoint characteristic additivity, support agreement
    and linearity. No extra source coordinate is used. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanAdditiveGroup
  ExteriorGrading FiniteExteriorPowers SmoothCompactSet
  LipschitzUP LipschitzBasic MetricLipschitzComposition MetricLipschitzCompactImage
  EuclideanCharacteristicCurrent EuclideanLebesgueDimensions MeasureUP
  CurrentSpaces CurrentOpenRestriction FlatCurrentsUP FlatCurrentUnion
  CompactCharacteristicCurrent EuclideanCompactLebesgueData
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzSupportAgreement EuclideanCompactSourceSeparation
  EuclideanCharacteristicTranslation UnsignedSourceTranslation UnsignedSourceUnion
  CompactLipschitzAmbientGluing UnsignedCurrentChartUP UnsignedCurrentChartAmbient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section UnsignedChartAdd.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R m)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation MX := (real_norm_metric_space hNX).
Local Notation MY := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullX := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation hFullY := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Local Notation Cell B hB := (@euclidean_characteristic_current R h2 m B hB).
Local Notation Flat := (@is_flat_current R h2 m m FullX hFullX).
Variable U : set Y.
Hypothesis hU : forall y, U y -> norm_domain_interior NY U y.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation Restrict := (@current_open_restriction R h2 n m
  U FullY hU hFullY (fun _ _ => Logic.I)).

(** Source for [ambient_unsigned_current_chart_add]: the
    finite-gluing step in the implication (1) to
    (3), Federer 4.1.28, p. 385. Positive
    source dimension is used solely to separate compact
    sources. Neither current is required nonzero, normal
    or finite-mass, and U may be nonconvex or empty. *)
Theorem ambient_unsigned_current_chart_add (T S : C) :
  (0<m)%N ->
  @is_ambient_unsigned_current_chart R h2 n m U hU T ->
  @is_ambient_unsigned_current_chart R h2 n m U hU S ->
  @is_ambient_unsigned_current_chart R h2 n m U hU (T+S).
Proof.
move=> hM [A0 [hA0 [f0 [hLip0 [hImage0 [hFlat0 hValue0]]]]]]
  [A1 [hA1 [f1 [hLip1 [hImage1 [hFlat1 hValue1]]]]]].
have [z hSeparate] := @positive_euclidean_compact_translate_disjoint R m hM
  (smooth_compact_carrier A0) (smooth_compact_carrier A1)
  (smooth_compact_is_compact A0) (smooth_compact_is_compact A1).
pose tau := @euclidean_translation R m z.
pose back := @euclidean_translation R m (-z).
pose hTau := @unsigned_source_translation_lipschitz R m z.
have hTauA1 : @is_metric_lipschitz R MX MX (smooth_compact_carrier A1) tau.
  have [L [hL hBound]] := hTau.
  exists L; split; first exact: hL.
  exact: (@metric_lipschitz_bound_restrict R MX MX FullX
    (smooth_compact_carrier A1) tau L (fun _ _ => Logic.I) hBound).
have hCompactB : @compact MX (tau @` smooth_compact_carrier A1).
  exact: (@metric_lipschitz_compact_image R MX MX
    (smooth_compact_carrier A1) tau (smooth_compact_is_compact A1) hTauA1).
pose B := @Build_smooth_compact_set R X NX hNX FullX
  (tau @` smooth_compact_carrier A1) (fun _ _ => Logic.I) hCompactB.
pose hB := @characteristic_translation_image_measurable R m z
  (smooth_compact_carrier A1) hA1.
pose fB := fun x => f1 (back x).
pose hBack := @unsigned_source_translation_lipschitz R m (-z).
pose hLipB := @metric_lipschitz_whole_composite R MX MX MY back f1 hBack hLip1.
have [hFlatB hTranslation] := @unsigned_source_translation_chart_image R h2 m n z
  (smooth_compact_carrier A1) hA1 hFlat1 f1 hLip1.
have hImageB : forall x, smooth_compact_carrier B x -> U (fB x).
  move=> x [y hy hEqual].
  rewrite -hEqual /fB /back /tau (@euclidean_translationK R m z y).
  exact: (@hImage1 y hy).
have hDisjoint : forall x, smooth_compact_carrier A0 x -> smooth_compact_carrier B x -> False.
  move=> x hx hBPoint; exact: (@hSeparate x hx hBPoint).
have [G [hLipG [hG0 hGB]]] := @compact_lipschitz_ambient_gluing_exists R m n
  A0 B f0 fB hDisjoint hLip0 hLipB.
pose A := smooth_compact_union A0 B.
pose hA := @euclidean_smooth_compact_lebesgue_measurable R m FullX A.
have hUnion := @unsigned_source_disjoint_union_current R h2 m
  (smooth_compact_carrier A0) (smooth_compact_carrier B) hA0 hB hA hDisjoint.
change (Cell (smooth_compact_carrier A) hA=
  Cell (smooth_compact_carrier A0) hA0+Cell (smooth_compact_carrier B) hB) in hUnion.
pose hCombination := @flat_current_linear_combination R h2 m m FullX hFullX
  1 (Cell (smooth_compact_carrier A0) hA0) (Cell (smooth_compact_carrier B) hB)
  hFlat0 hFlatB.
have hFlatA : Flat (Cell (smooth_compact_carrier A) hA).
  rewrite hUnion.
  have h := hCombination; by rewrite scale1r in h.
have hSourceEqual : 1*:Cell (smooth_compact_carrier A0) hA0+
    Cell (smooth_compact_carrier B) hB=Cell (smooth_compact_carrier A) hA.
  by rewrite scale1r hUnion.
pose hLocalG := @metric_lipschitz_is_local R MX MY FullX G hLipG.
pose hLocal0 := @metric_lipschitz_is_local R MX MY FullX f0 hLip0.
pose hLocalB := @metric_lipschitz_is_local R MX MY FullX fB hLipB.
have hPushEqual := @current_flat_lipschitz_pushforward_congruence R h2 m n m
  FullX FullY hFullX hFullY G (fun _ _ => Logic.I) hLocalG
  (1*:Cell (smooth_compact_carrier A0) hA0+Cell (smooth_compact_carrier B) hB)
  (Cell (smooth_compact_carrier A) hA) hCombination hFlatA hSourceEqual.
have hPushLinear := @current_flat_lipschitz_pushforward_linear R h2 m n m
  FullX FullY hFullX hFullY G (fun _ _ => Logic.I) hLocalG
  1 (Cell (smooth_compact_carrier A0) hA0) (Cell (smooth_compact_carrier B) hB)
  hFlat0 hFlatB.
have hPush := eq_trans (esym hPushEqual) hPushLinear.
rewrite scale1r in hPush.
have hSupport0 := (@compact_characteristic_current_properties R h2 m m
  (smooth_compact_carrier A0) hA0 (e_lambda (@coordinate_basis R m) (ord_tuple m))
  A0 (fun x hx => hx)).2.
have hSupportB := (@compact_characteristic_current_properties R h2 m m
  (smooth_compact_carrier B) hB (e_lambda (@coordinate_basis R m) (ord_tuple m))
  B (fun x hx => hx)).2.
have hAgreement0 : forall x, @current_support R h2 m FullX hFullX m
    (Cell (smooth_compact_carrier A0) hA0) x -> G x=f0 x.
  move=> x hx; exact: (@hG0 x (@hSupport0 x hx)).
have hAgreementB : forall x, @current_support R h2 m FullX hFullX m
    (Cell (smooth_compact_carrier B) hB) x -> G x=fB x.
  move=> x hx; exact: (@hGB x (@hSupportB x hx)).
have hCompare0 := @current_flat_lipschitz_support_agreement R h2 m n m
  FullX FullY hFullX hFullY G f0 (fun _ _ => Logic.I) (fun _ _ => Logic.I)
  hLocalG hLocal0 (Cell (smooth_compact_carrier A0) hA0) hFlat0 hAgreement0.
have hCompareB := @current_flat_lipschitz_support_agreement R h2 m n m
  FullX FullY hFullX hFullY G fB (fun _ _ => Logic.I) (fun _ _ => Logic.I)
  hLocalG hLocalB (Cell (smooth_compact_carrier B) hB) hFlatB hAgreementB.
have hSum := eq_trans hPush (congr2 (fun Q P => Q+P)
  hCompare0 (eq_trans hCompareB hTranslation)).
have hImageA : forall x, smooth_compact_carrier A x -> U (G x).
  move=> x [hx|hx].
  - rewrite (@hG0 x hx); exact: (@hImage0 x hx).
  - rewrite (@hGB x hx); exact: (@hImageB x hx).
exists A,hA,G,hLipG,hImageA,hFlatA.
have hRestricted := congr1 (fun Q => Restrict Q) hSum.
rewrite (linD (hom_linear Restrict)) hValue0 hValue1 in hRestricted.
exact: hRestricted.
Qed.
End UnsignedChartAdd.
