(** Federer (1969), 4.2.26, p. 430. The variation and Hausdorff
    image bounds give a quantitative bound for the image of a
    representative under a bi-Lipschitz change of coordinates. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormClassZeroArithmetic InnerNorm InnerMetric
  Hom HomSpaceTopology EuclideanHomOperator NormDifferentialLipschitzBound
  Rademacher EuclideanLebesgueDimensions MeasureAlmostUP MeasureAlmostBasic
  InnerOwnNormTopology HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP VitaliNonmeasurableSet
  CurrentDomain CurrentSpaces FlatCurrentsUP IntegralCurrentClassesUP
  RectifiableCurrentBasic CurrentMassSealed CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentProperSupportDomain
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzMajorantVariation
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureBasic SummableRealFunctionUP MeasurePushforward
  MeasureDensity MeasureScaleIntegral
  RadonBorelRegularity BorelRegularMeasureUP HausdorffMeasure
  HausdorffLipschitzImages CurrentDilation
  CurrentCompactMajorantApproximationUP
  NormalTopCoefficient NuRepresentativeDefinition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuRepresentativeLipschitzVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation hU := (@normal_top_base_interior R n).
Local Notation UT := (current_domain R n setT).
Local Notation C := (@current_space R h2 n setT hU m).
Local Notation rep := (@is_integration_representable_current R h2 n m setT hU).
Local Notation Gamma T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n m setT hU T hT).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation hImage := (fun (_ : X) (_ : True) => Logic.I).
Variables f g : X -> X.
Hypothesis hLocal : @is_locally_metric_lipschitz R XT XT setT f.
Variables (T : C) (hT : @is_flat_current R h2 n m setT hU T).
Local Notation Q := (@CurrentFlatLipschitzPushforward.value R h2 n n m
  setT setT hU hU f hImage hLocal T hT).
Variable L : R.

(** Source for [nu_representative_lipschitz_variation]: the
    near-identity change of variables in Federer 4.2.26, p. 430.
    Bound the image variation with 4.1.14 and the Hausdorff
    measure of inverse images with 2.10.11. This bound will be
    rounded using the integer density of 4.1.28. *)
Lemma nu_representative_lipschitz_variation :
  @nu_representative R h2 n setT hU nu m T ->
  0 < L ->
  (forall x, g (f x) = x) -> (forall y, f (g y) = y) ->
  @is_metric_lipschitz_bound R XT XT setT f L ->
  @is_metric_lipschitz_bound R XT XT setT g L ->
  exists hQ : rep Q, forall A : set XT,
    (Gamma Q hQ A <=
      (((L ^+ m) * (nu%:R / 2) * (L ^+ m))%R)%:E * H A)%E.
Proof.
move=> hRep hL hgf hfg hLipF hLipG.
have [K hK] := hRep.1.
have hFin := rectifiable_current_finite_mass hK.
have hSigma := @norm_class_zero_constant R X R^o NX
  (fun t : R^o => `|t|) (@scalar_absolute_value_norm R) setT L hU.
have hLF x y : NX (f x - f y) <= L * NX (x - y).
  exact: (hLipF.2 x y I I).
have hLipI : @is_metric_lipschitz R IT IT setT f.
  by exists L.
have hMaj : @is_current_ae_differential_majorant R n n setT f
    (fun _ => L).
  apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R n)
    _ (federer_3_1_6 hLipI)) => x [D hD] _.
  exists D; split; first exact: hD.
  apply: hom_operator_norm_least; first exact: ltW hL.
  exact: (norm_differential_global_lipschitz_bound hNX hNX hD hLF).
have [hS [hQ hBound]] := @current_flat_lipschitz_majorant_variation R h2
  n n m setT setT hU hU f hImage hLocal T hT hFin (fun _ => L) hSigma hMaj.
exists hQ=> A.
pose mu := @NormalisedCurrent.measure R h2 n m setT hU T hS.
have hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m setT hU T hS).
have hm := distribution_representation_measure hBase.
have hReg := borel_regular_is_regular hm
  (radon_borel_regular hm (distribution_representation_radon hBase)).
have hPow : 0 < L ^+ m by rewrite exprn_gt0.
have eD := @current_dilation_constant_density R UT mu hm
  (L ^+ m) hReg hPow.
have ePush : f @^-1` A = g @` A.
  apply/seteqP; split.
  - move=> x hx; by exists (f x); last rewrite hgf.
  - move=> x [y hy <-]; change (A (f (g y))); by rewrite hfg.
have eDom : @current_map_on_domain R n n setT setT f hImage @^-1`
      (@set_val XT setT @^-1` A) =
      @set_val XT setT @^-1` (f @^-1` A).
  by apply/seteqP; split.
pose q := ((((L ^+ m) * (nu%:R / 2) * (L ^+ m))%R)%:E * H A)%E.
change (Gamma Q hQ A <= q)%E.
rewrite current_open_ambient_variation_actual /measure_pushforward.
apply: (le_trans (hBound hS hQ _) _).
change (measure_with_density mu
  (@real_total_integrand R UT (fun _ => (L ^+ m)%R))
  (@current_map_on_domain R n n setT setT f hImage @^-1`
    (@set_val XT setT @^-1` A)) <= q)%E.
rewrite eD eDom /measure_scale.
have eG := @CurrentOpenAmbientVariation.laws R h2 n m setT hU T hS
  (f @^-1` A).
rewrite /mu -eG.
have hB := @nu_representative_bound R h2 n setT hU nu m T hRep hS
  (f @^-1` A).
have hHG := @hausdorff_lipschitz_image_bound R IT IT g L m hLipG A.
have hPowE : (0 <= (L ^+ m)%:E)%E by rewrite lee_fin ltW.
apply: (le_trans (lee_wpmul2l hPowE hB) _).
rewrite /q ePush muleA -EFinM.
rewrite [(((L ^+ m) * (nu%:R / 2) * (L ^+ m))%R)%:E]EFinM.
rewrite -muleA.
apply: lee_wpmul2l.
  rewrite lee_fin.
  have hc : (0 : R) <= nu%:R / 2 by rewrite divr_ge0 ?ler0n.
  exact: (mulr_ge0 (ltW hPow) hc).
exact: hHG.
Qed.
End NuRepresentativeLipschitzVariation.
