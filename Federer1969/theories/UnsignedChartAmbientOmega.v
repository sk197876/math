(** Federer (1969), 4.1.28, p. 385:
    apply the original area formula to the
    actual compact characteristic source of one
    unsigned chart. Kirszbraun changes only the
    ambient analytic representative; the original open-U
    image is recovered by the earlier naturality laws. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct ExteriorGrading FiniteExteriorPowers
  CurrentSpaces CurrentSupportGeometry CurrentOpenRestriction CurrentOpenRestrictionSupport
  SmoothCompactSet SmoothCompactImage LipschitzUP LipschitzBasic KirszbraunTheorem
  FlatCurrentsUP EuclideanLebesgueDimensions MeasureUP
  EuclideanCharacteristicCurrent OpenEuclideanCharacteristicCurrent
  CompactSummableMultivectors CompactSummableMultivectorAmbient
  CompactSummableMultivectorDensity CurrentLipschitzLebesgueActionDensity
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentLipschitzCompactImage CurrentLipschitzAmbientExtensionImage
  EuclideanCompactCharacteristicField UnsignedCurrentChartUP CharacteristicFunctionSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section AmbientUnsignedOmega.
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
Local Notation hX := (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation hY := (fun (y : Y) (_ : True) => norm_full_domain_interior NY y).
Variable U : set Y.
Hypothesis hU : forall y, U y -> norm_domain_interior NY U y.
Variable Q : @current_space R h2 n U hU m.

(** Source for [unsigned_current_chart_compact_support]: the
    compact characteristic chart has actual compact
    image support in the original U, as
    used in 4.1.28, p. 385. No
    flat index at its support is asserted. *)
Lemma unsigned_current_chart_compact_support :
  @is_unsigned_current_chart R h2 n m U hU Q ->
  @compact MY (@current_support R h2 n U hU m Q).
Proof.
move=> [Z [hZ [A [hA [f [hImage [hLip [hFlat hValue]]]]]]]].
pose hLocal := @metric_lipschitz_is_local R MX MY Z f hLip.
pose Source := @open_euclidean_characteristic_current R h2 m Z hZ (smooth_compact_carrier A) hA.
pose K := @current_lipschitz_compact_image R m n Z U hZ f hImage hLocal A.
have hSource : @current_support R h2 m Z hZ m Source `<=` smooth_compact_carrier A.
  apply: subset_trans (@current_open_restriction_support_subset R h2 m m Z FullX hZ hX
    (fun _ _ => Logic.I) (@euclidean_characteristic_current R h2 m (smooth_compact_carrier A) hA)) _.
  exact: (@euclidean_compact_characteristic_support R h2 m Z A hA).
have hSupport := @current_flat_lipschitz_pushforward_support R h2 m n m
  Z U hZ hU f hImage hLocal Source hFlat.
apply: (@current_support_compact_bound R h2 n m U hU K Q)=> y hy.
rewrite -hValue in hy.
have [x hx hXY] := hSupport y hy.
change ((f @` smooth_compact_carrier A) y).
exists x; last exact: hXY; exact: hSource x hx.
Qed.

(** Source for [unsigned_current_chart_ambient_omega]: a genuine
    original chart gives an actual compact Omega
    characteristic field and a globally agreeing
    ambient map for 4.1.28, p. 385.
    The image condition stays only on A. *)
Theorem unsigned_current_chart_ambient_omega :
  @is_unsigned_current_chart R h2 n m U hU Q ->
  exists A : smooth_compact_set hNX FullX,
  exists hA : measure_measurable (@euclidean_lebesgue_measure R m) (smooth_compact_carrier A),
  exists xi : @compact_summable_multivector_space R h2 m m FullX hX,
  exists f : X -> Y,
  exists hLip : @is_metric_lipschitz R MX MY FullX f,
    (forall x, @compact_summable_multivector_ambient_value R h2 m m FullX hX xi x=
      @CharacteristicFunction.value R X (smooth_compact_carrier A) x*:
        e_lambda (@coordinate_basis R m) (ord_tuple m)) /\
    (forall x, smooth_compact_carrier A x -> U (f x)) /\
    @current_open_restriction R h2 n m U FullY hU hY (fun _ _ => Logic.I)
      (@CurrentFlatLipschitzPushforward.value R h2 m n m FullX FullY hX hY f
        (fun _ _ => Logic.I) (@metric_lipschitz_is_local R MX MY FullX f hLip)
        (@compact_summable_multivector_current R h2 m m FullX hX xi)
        (@current_lipschitz_lebesgue_action_density_flat R h2 m m FullX hX xi))=Q.
Proof.
move=> [Z [hZ [A [hA [f [hImage [hLip [hFlat hValue]]]]]]]].
have [g [hGlobal [hAgreement _]]] := @federer_2_10_43 R m n Z f hLip.
have [xi [hXi hCurrent]] := @euclidean_compact_characteristic_field_exists R h2 m Z A hA.
pose AFull := @Build_smooth_compact_set R X NX hNX FullX (smooth_compact_carrier A)
  (fun _ _ => Logic.I) (smooth_compact_is_compact A).
pose S := @compact_summable_multivector_current R h2 m m FullX hX xi.
pose RZ := @current_open_restriction R h2 m m Z FullX hZ hX (fun _ _ => Logic.I).
pose Source := @open_euclidean_characteristic_current R h2 m Z hZ (smooth_compact_carrier A) hA.
have hSource : RZ S=Source by rewrite /S hCurrent.
have hRestricted : @is_flat_current R h2 m m Z hZ (RZ S) by rewrite hSource.
have hSupportS : @current_support R h2 m FullX hX m S `<=` Z.
  rewrite /S hCurrent; exact: subset_trans
    (@euclidean_compact_characteristic_support R h2 m Z A hA) (smooth_compact_in_domain A).
pose hLocal := @metric_lipschitz_is_local R MX MY Z f hLip.
have hNatural := @current_lipschitz_ambient_extension_image R h2 m n m Z U hZ hU
  f g hImage hLocal hGlobal hAgreement S
  (@current_lipschitz_lebesgue_action_density_flat R h2 m m FullX hX xi) hSupportS hRestricted.
have hCongruence := @current_flat_lipschitz_pushforward_congruence R h2 m n m Z U hZ hU
  f hImage hLocal (RZ S) Source hRestricted hFlat hSource.
exists AFull,hA,xi,g,hGlobal; split; first exact: hXi.
split.
- move=> x hx; rewrite (@hAgreement x (smooth_compact_in_domain A x hx)).
  exact: (@hImage x (smooth_compact_in_domain A x hx)).
- exact: eq_trans hNatural (eq_trans hCongruence hValue).
Qed.
End AmbientUnsignedOmega.
