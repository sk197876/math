(** Federer (1969), 4.1.28, p. 386:
    derive a finite Hausdorff carrier
    for (5) implies (4). The
    positive integer metric densities supply
    the one-half threshold in the
    preceding finite-carrier lemma. The
    original compact support and all-set
    absolute-continuity statements remain unchanged. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerOwnNormTopology
  NormBoundedLinearTopology CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  CurrentMassSealed NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws CurrentCompactOpenAmbientVariation
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureAbsoluteContinuity
  MeasureRestriction MeasurePushforward MeasureNullModification MetricDensities
  PartialFunctionUP BorelRegularMeasureUP RadonBorelRegularity TopologicalBorel
  HausdorffMeasure RectifiableSetUP LipschitzUP FiniteMeasureRectifiableImages
  FiniteDensityRectifiableCarrier.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section NormalisedFiniteCarrier.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation IT:=(inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H:=( @hausdorff_measure R IT m).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation UT:=(current_domain R n U).
Variable T:@current_space R h2 n U hU m.
Hypothesis hCompact:@compact XT (@current_support R h2 n U hU m T).
Hypothesis hT:@is_integration_representable_current R h2 n m U hU T.
Local Notation Gamma:=( @CurrentOpenAmbientVariation.value R h2 n m U hU T hT).
Local Notation mu:=( @NormalisedCurrent.measure R h2 n m U hU T hT).

(** Source for [normalised_rectifiable_finite_carrier]: a
    carrier for the original construction
    B and eta in (5) implies
    (4), 4.1.28, p. 386.
    Neither finiteness of H^m(U)
    nor any chosen density identity
    is an input to this step. *)
Theorem normalised_rectifiable_finite_carrier:
  (@CurrentMass.value R h2 n m U hU T < +oo)%E->
  @is_measure_m_rectifiable R XT Gamma m U->
  measure_almost_everywhere mu [set u:UT|
    exists q:nat,(0<q)%N /\
      partial_function_graph (@metric_density R XT m Gamma) (set_val u) (q%:R)%:E]->
  exists B:set X,
    @borel_set IT B /\ @is_measure_m_rectifiable R IT H m B /\
    B `<=` (@current_support R h2 n U hU m T) /\
    measure_almost_everywhere Gamma B /\
    is_absolutely_continuous_measure Gamma (measure_restrict H B) /\
    is_absolutely_continuous_measure (measure_restrict H B) Gamma.
Proof.
move=>hMass hRect hInteger.
have hGamma:=@current_open_ambient_variation_measure R h2 n m U hU T hT.
have hGammaRadon:=@current_compact_open_ambient_variation_radon
  R h2 n m U hU T hT hCompact.
have hGammaBorel:=radon_borel_regular hGamma hGammaRadon.
have hFinite:(Gamma setT < +oo)%E.
  by rewrite (@current_open_ambient_variation_total R h2 n m U hU T hT).
have hUOpen:@open XT U.
  rewrite openE=>x hx.
  exact:(@norm_domain_interior_neighbourhood R X NX hNX U x).1 (@hU x hx).
have hSupportClosed:@closed XT (@current_support R h2 n U hU m T).
  exact:compact_closed (@metric_hausdorff R XT) hCompact.
have hUAlmost:measure_almost_everywhere Gamma U.
  exact:(@current_open_ambient_variation_outside_domain R h2 n m U hU T hT).
have hSupportAlmost:measure_almost_everywhere Gamma (@current_support R h2 n U hU m T).
  exact:(@current_open_ambient_variation_carried R h2 n m U hU T hT).
have hOriginalDensity:measure_almost_everywhere Gamma [set x:X|
    exists q:nat,(0<q)%N /\
      partial_function_graph (@metric_density R XT m Gamma) x (q%:R)%:E].
  pose P:=[set x:X|exists q:nat,(0<q)%N /\
    partial_function_graph (@metric_density R XT m Gamma) x (q%:R)%:E].
  change (Gamma (~` P)=0%E).
  rewrite ((@CurrentOpenAmbientVariation.laws R h2 n m U hU T hT) (~` P)).
  apply:(measure_null_subset
    (distribution_representation_measure (normalised_distribution_representation_laws
      (@NormalisedCurrent.laws R h2 n m U hU T hT))) _ hInteger).
  move=>u hNot hAt;exact:hNot hAt.
have hUpper:measure_almost_everywhere Gamma [set x:XT|
    ((1/2:R)%:E<upper_metric_density m Gamma x < +oo)%E].
  apply:(measure_almost_everywhere_mono hGamma _ hOriginalDensity)=>x [q [hQ hValue]].
  change (upper_metric_density m Gamma x=(q%:R)%:E /\
    lower_metric_density m Gamma x=(q%:R)%:E) in hValue.
  change (is_true (((1/2:R)%:E < upper_metric_density m Gamma x < +oo)%E)).
  rewrite hValue.1;apply/andP;split;last exact:ltry.
  rewrite lte_fin.
  have hOne:(1:R)<=q%:R by rewrite ler1n.
  have hHalf:(1/2:R)<1 by lra.
  exact:lt_le_trans hHalf hOne.
have[B [hB [hBSubset [hBRect [hBAlmost [hGammaH hBound]]]]]]:=
  @finite_density_rectifiable_carrier R XT m Gamma U
    (@current_support R h2 n U hU m T)
    hGamma hGammaBorel hFinite hRect (open_borel_set hUOpen)
    hUAlmost hSupportClosed hSupportAlmost hUpper.
have hHausdorff:@hausdorff_measure R XT m=H.
  apply:funext=>A;exact:(@inner_own_norm_hausdorff R X
    (@euclidean_inner_product R n) (@euclidean_inner_productP R n) m A).
have hIdentity:@is_metric_lipschitz R XT IT B (fun x=>x).
  exists 1%R;split;first exact:ltr01.
  split;first exact:ler01.
  move=>x y _ _;change (is_true (NX (x-y)<=1*NX (x-y)));by rewrite mul1r.
have hInnerRect:=@hausdorff_measure_rectifiable_lipschitz_image R XT IT m B
  (fun x=>x) hIdentity hBRect.
rewrite image_id in hInnerRect.
have hRho:=measure_restrict_is_measure (@hausdorff_measure_is_measure R IT m) B.
have hReverse:is_absolutely_continuous_measure (measure_restrict H B) Gamma.
  move=>A hNull;have h:=hBound A.
  rewrite hHausdorff hNull mule0 in h.
  apply/eqP;by rewrite eq_le h (measure_nonnegative hRho A).
have hForward:is_absolutely_continuous_measure Gamma (measure_restrict H B).
  move=>A hNull.
  have hInnerNull:@hausdorff_measure R XT m (B `&` A)=0%E.
    by rewrite hHausdorff.
  have hInside:Gamma (B `&` A)=0%E:=hGammaH _ hInnerNull.
  apply:(measure_null_subset hGamma _ (measure_null_union hGamma hBAlmost hInside))
    =>x hx.
  case:(pselect (B x))=>hBx;last by left.
  right;by split.
exists B;split;first exact:(inner_own_norm_borel_iff (@euclidean_inner_productP R n) B).2 hB.
split;first exact:hInnerRect.
split;first by move=>x hx;exact:(@hBSubset x hx).1.
split;first exact:hBAlmost.
by split.
Qed.
End NormalisedFiniteCarrier.
