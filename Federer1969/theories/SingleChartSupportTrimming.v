(** Federer (1969), 4.1.28, p. 385:
    trim the original single chart to the exact
    compact A intersect f-inverse(spt T), then work
    on Z intersect f-inverse(IntK). The actual chart
    map remains f. Kirszbraun supplies only an ambient
    representative for the first-action limit; source and
    target naturality recover the original open-U images. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading CurrentSpaces CurrentOpenRestriction SmoothCompactSet
  LipschitzUP LipschitzBasic KirszbraunTheorem FlatCurrentsUP
  EuclideanLebesgueDimensions MeasureUP EuclideanCharacteristicCurrent
  OpenEuclideanCharacteristicCurrent CurrentCharacteristicSupportClosure
  CompactSummableMultivectors CompactSummableMultivectorDensity CompactSummableMultivectorAmbient
  CurrentLipschitzLebesgueActionDensity CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentMassSealed CharacteristicFunctionUP
  CharacteristicFunctionSealed CharacteristicPullbackIntersection
  EuclideanCompactCharacteristicField CurrentLipschitzAmbientExtensionImage
  LipschitzSupportTrimMass SingleChartSupportTrimmingGeometry.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SingleChartSupportTrimming.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables m n : nat.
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
Local Notation hX := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation hY := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Variables (Z : set X) (U : set Y).
Hypothesis hZ : forall x, Z x -> norm_domain_interior NX Z x.
Hypothesis hU : forall y, U y -> norm_domain_interior NY U y.
Variable A : smooth_compact_set hNX Z.
Hypothesis hA : measure_measurable (@euclidean_lebesgue_measure R m) (smooth_compact_carrier A).
Variable f : X -> Y.
Hypothesis hImage : forall x, Z x -> U (f x).
Hypothesis hLip : @is_metric_lipschitz R MX MY Z f.
Local Notation hLocal := (@metric_lipschitz_is_local R MX MY Z f hLip).
Local Notation SourceA := (@open_euclidean_characteristic_current R h2 m Z hZ
  (smooth_compact_carrier A) hA).
Hypothesis hFlat : @is_flat_current R h2 m m Z hZ SourceA.
Local Notation Q := (@CurrentFlatLipschitzPushforward.value R h2 m n m
  Z U hZ hU f hImage hLocal SourceA hFlat).
Local Notation M := (@CurrentMass.value R h2 n m U hU).

(** Source for [single_chart_support_trimming]: the
    exact support-trimmed approximation used in (3)
    implies (2) of 4.1.28, p. 385.
    Every original interior compact K is allowed;
    finite mass of the error follows from the
    caller's original tolerance in the final consumer. *)
Theorem single_chart_support_trimming
    (K : smooth_compact_set hNY U) (T : @current_space R h2 n U hU m)
    (hInterior : forall y, @current_support R h2 n U hU m T y ->
      norm_domain_interior NY (smooth_compact_carrier K) y) :
  (M (T-Q)< +oo)%E ->
  exists W : set X,
  exists hW : forall x, W x -> norm_domain_interior NX W x,
  exists C : smooth_compact_set hNX W,
  exists hC : measure_measurable (@euclidean_lebesgue_measure R m) (smooth_compact_carrier C),
  exists hImageW : forall x, W x -> U (f x),
  exists hLipW : @is_metric_lipschitz R MX MY W f,
  exists hFlatC : @is_flat_current R h2 m m W hW
    (@open_euclidean_characteristic_current R h2 m W hW (smooth_compact_carrier C) hC),
    (W `<=` Z) /\
    (forall x, W x -> @interior MY (smooth_compact_carrier K) (f x)) /\
    smooth_compact_carrier C=[set x | smooth_compact_carrier A x /\
      @current_support R h2 n U hU m T (f x)] /\
    (M (T-@CurrentFlatLipschitzPushforward.value R h2 m n m W U hW hU
      f hImageW (@metric_lipschitz_is_local R MX MY W f hLipW)
      (@open_euclidean_characteristic_current R h2 m W hW (smooth_compact_carrier C) hC)
      hFlatC)<=M (T-Q))%E.
Proof.
move=> hFinite.
have [g [hGlobal [hAgreement _]]] := @federer_2_10_43 R m n Z f hLip.
have [B [hB [W [hW [C [hC [hWZ [hWInner hCarrier]]]]]]]] :=
  @single_chart_support_trimming_geometry R h2 m n Z U hZ hU A
    g hGlobal K T hInterior.
pose hImageW := fun (x : X) (hx : W x) => @hImage x (@hWZ x hx).
have hLipW : @is_metric_lipschitz R MX MY W f.
  have [L [hL hBound]] := hLip.
  exists L; split; first exact: hL.
  exact: (@metric_lipschitz_bound_restrict R MX MY Z W f L hWZ hBound).
pose hLocalW := @metric_lipschitz_is_local R MX MY W f hLipW.
pose hFlatC := @euclidean_compact_characteristic_open_flat R h2 m W hW C hC.
have [xi [hXi hXiCurrent]] := @euclidean_compact_characteristic_field_exists R h2 m Z A hA.
have [zeta [hZeta hZetaCurrent]] := @euclidean_compact_characteristic_field_exists R h2 m W C hC.
pose density := @compact_summable_multivector_current R h2 m m FullX hX.
pose raw := @compact_summable_multivector_ambient_value R h2 m m FullX hX.
fold density in hXiCurrent, hZetaCurrent.
fold raw in hXi, hZeta.
pose flat := @current_lipschitz_lebesgue_action_density_flat R h2 m m FullX hX.
pose hGLocal := @metric_lipschitz_is_local R MX MY FullX g hGlobal.
pose image := fun (x : X) (_ : True) => Logic.I.
pose QFull z := @CurrentFlatLipschitzPushforward.value R h2 m n m
  FullX FullY hX hY g image hGLocal (density z) (flat z).
pose restrictTarget := @current_open_restriction R h2 n m U FullY hU hY
  (fun _ _ => Logic.I).
pose restrictZ := @current_open_restriction R h2 m m Z FullX hZ hX (fun _ _ => Logic.I).
pose restrictW := @current_open_restriction R h2 m m W FullX hW hX (fun _ _ => Logic.I).
have hSupportXi : @current_support R h2 m FullX hX m (density xi) `<=` Z.
  rewrite hXiCurrent; exact: subset_trans
    (@euclidean_compact_characteristic_support R h2 m Z A hA) (smooth_compact_in_domain A).
have hSupportZeta : @current_support R h2 m FullX hX m (density zeta) `<=` W.
  rewrite hZetaCurrent; exact: subset_trans
    (@euclidean_compact_characteristic_support R h2 m W C hC) (smooth_compact_in_domain C).
have hSourceXi : restrictZ (density xi)=SourceA by rewrite hXiCurrent.
have hSourceZeta : restrictW (density zeta)=
    @open_euclidean_characteristic_current R h2 m W hW (smooth_compact_carrier C) hC.
  by rewrite hZetaCurrent.
have hFlatXiZ : @is_flat_current R h2 m m Z hZ (restrictZ (density xi)).
  by rewrite hSourceXi.
have hFlatZetaW : @is_flat_current R h2 m m W hW (restrictW (density zeta)).
  by rewrite hSourceZeta.
have hXiImage := @current_lipschitz_ambient_extension_image R h2 m n m Z U hZ hU
  f g hImage hLocal hGlobal hAgreement (density xi) (flat xi) hSupportXi hFlatXiZ.
have hXiChange := @current_flat_lipschitz_pushforward_congruence R h2 m n m Z U hZ hU
  f hImage hLocal (restrictZ (density xi)) SourceA hFlatXiZ hFlat hSourceXi.
have hOriginalXi : restrictTarget (QFull xi)=Q := eq_trans hXiImage hXiChange.
have hAgreementW : forall x, W x -> g x=f x.
  move=> x hx; exact: (@hAgreement x (@hWZ x hx)).
have hZetaImage := @current_lipschitz_ambient_extension_image R h2 m n m W U hW hU
  f g hImageW hLocalW hGlobal hAgreementW
  (density zeta) (flat zeta) hSupportZeta hFlatZetaW.
have hZetaChange := @current_flat_lipschitz_pushforward_congruence R h2 m n m W U hW hU
  f hImageW hLocalW (restrictW (density zeta))
  (@open_euclidean_characteristic_current R h2 m W hW (smooth_compact_carrier C) hC)
  hFlatZetaW hFlatC hSourceZeta.
have hOriginalZeta : restrictTarget (QFull zeta)=
    @CurrentFlatLipschitzPushforward.value R h2 m n m W U hW hU f hImageW hLocalW
      (@open_euclidean_characteristic_current R h2 m W hW (smooth_compact_carrier C) hC) hFlatC :=
  eq_trans hZetaImage hZetaChange.
have hTrimSet : smooth_compact_carrier C=
    [set x | smooth_compact_carrier A x /\ smooth_compact_carrier B (g x)].
  by rewrite hB.
have hTrim : forall x, raw zeta x=
    (@CharacteristicFunction.value R Y (smooth_compact_carrier B) (g x))*:raw xi x.
  move=> x; rewrite (@hZeta x) (@hXi x) scalerA hTrimSet.
  by rewrite (@characteristic_pullback_intersection_product R X Y
    (smooth_compact_carrier A) (smooth_compact_carrier B) g x).
have hTSupport : @current_support R h2 n U hU m T `<=` smooth_compact_carrier B.
  by rewrite hB.
have hFiniteXi : (M (T-restrictTarget (QFull xi))< +oo)%E.
  by rewrite hOriginalXi.
have hMass := @lipschitz_support_trim_mass R h2 m n U hU g hGlobal
  xi zeta B T hTSupport hTrim hFiniteXi.
change (is_true (M (T-restrictTarget (QFull zeta)) <= M (T-restrictTarget (QFull xi)))%E) in hMass.
rewrite hOriginalXi hOriginalZeta in hMass.
exists W,hW,C,hC,hImageW,hLipW,hFlatC; split; first exact: hWZ.
split.
- move=> x hx; rewrite -(@hAgreementW x hx); exact: (@hWInner x hx).
- split; last exact: hMass.
  rewrite hCarrier; apply: funext=> x; apply: propext; split.
  + move=> [hxA hxS]; split; first exact: hxA.
    by rewrite -(@hAgreement x (smooth_compact_in_domain A x hxA)).
  + move=> [hxA hxS]; split; first exact: hxA.
    by rewrite (@hAgreement x (smooth_compact_in_domain A x hxA)).
Qed.
End SingleChartSupportTrimming.
