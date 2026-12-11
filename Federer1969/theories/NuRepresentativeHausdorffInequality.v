(** Federer (1969), 4.2.26, p. 431. Hausdorff measure of a
    subset of the positive integer density locus is estimated
    by the original and modular variations. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormDifferentialUP HilbertFormCompactness NormMetric
  CurrentSpaces CurrentIntegrationCriterion CurrentMassSealed
  CurrentFiniteMassRepresentation CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws IntegralCurrentClassesUP
  RectifiableCurrentBasic IntegralCurrentInclusions
  FlatChainsModNuSplit FlatChainsModNuSize FlatChainsModNuCongruence
  FlatChainsModNuMass FlatChainsModNuMassApprox
  HausdorffMeasure MetricDensities PartialFunctionUP
  MeasureUP MeasureDensityUP MeasureDensity MeasurePushforward
  SummableRealFunctionUP
  NuRepresentativeDefinition NuRepresentativeDecomposition
  NuRepresentativeHausdorffAmplitude NuRepresentativeHausdorffComparison
  NuRepresentativeHausdorffVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuHausdorffInequality.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation H := (@hausdorff_measure R IT m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable nu : nat.
Hypothesis hnu : (0 < nu)%N.
Local Notation CT := (@current_space R h2 n U hU m).
Local Notation Rect := (@is_rectifiable_current R h2 n U hU m).
Local Notation rep :=
  (@is_integration_representable_current R h2 n m U hU).
Local Notation Representative := (@nu_representative R h2 n U hU nu m).
Local Notation gamma T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n m U hU T hT).
Local Notation M := (@CurrentMass.value R h2 n m U hU).
Local Notation GammaNu T :=
  (measure_pushforward (@set_val XT U) (@nu_variation R h2 n U hU nu m T)).
Local Notation GIF := (@is_integral_flat_current R h2 n U hU m).

(** Source for [nu_hausdorff_inequality_from_representative_variation]:
    the displayed Hausdorff inequality of Federer 4.2.26, p. 431.
    This proof uses the immediately preceding identity of modular
    and ordinary variation for representatives, p. 430. *)
Theorem nu_hausdorff_inequality_from_representative_variation
    (hRepVariation : forall (T : CT) (hT : rep T),
      Representative T -> GammaNu T = gamma T hT)
    (S : CT) (hS : rep S) (W : set XT) :
  Rect S ->
  (forall x, W x -> exists t : \bar R,
    partial_function_graph (@metric_density R XT m (gamma S hS)) x t /\
      (1 <= t)%E) ->
  (H W <= (((nu%:R : R)^-1)%:E) * gamma S hS W + GammaNu S W)%E.
Proof.
move=> hRS hW.
have [T [Q [hRT [hRQ hSum]]]] :=
  @federer_4_2_26_representative_decomposition R h2 n m U hU nu hnu S hRS.
have hRectT := hRT.1.
have [KT hTK] := hRectT.
have [KQ hQK] := hRQ.
have [KS hSK] := hRS.
have hMT := @rectifiable_current_finite_mass R h2 n m U hU KT T hTK.
have hMQ := @rectifiable_current_finite_mass R h2 n m U hU KQ Q hQK.
have hMS := @rectifiable_current_finite_mass R h2 n m U hU KS S hSK.
have hT := current_finite_mass_representation hMT.
have hQ := current_finite_mass_representation hMQ.
have hDT := @nu_rectifiable_integer_amplitude R h2 n m U hU T hT hRectT.
have hDQ := @nu_rectifiable_integer_amplitude R h2 n m U hU Q hQ hRQ.
have hDS := @nu_rectifiable_integer_amplitude R h2 n m U hU S hS hRS.
have [L [t [_ [_ hVarT]]]] := hDT.
have [J [q [_ [_ hVarQ]]]] := hDQ.
have [K [s [_ [_ [hVarS hAtS]]]]] := hDS.
have hH := @hausdorff_measure_is_measure R IT m.
have hGS := @current_open_ambient_variation_measure R h2 n m U hU S hS.
have hGT := @current_open_ambient_variation_measure R h2 n m U hU T hT.
have hGQ := @current_open_ambient_variation_measure R h2 n m U hU Q hQ.
have hW' x : W x ->
    partial_function_graph (@metric_density R XT m (gamma S hS))
      x ((s x)%:R)%:E -> (0 < s x)%N.
  move=> hx hGraph.
  have [v [hv hLe]] := hW x hx.
  by move: hLe; rewrite (partial_function_single_valued hv hGraph)
    lee_fin ler1n.
have hc : 0 < (nu%:R : R) by rewrite ltr0n.
have hOrdinary := @nu_hausdorff_integer_density_comparison R X H
  (gamma S hS) (gamma T hT) (gamma Q hQ) s t q (nu%:R : R) W _
  hH hGS hGT hGQ
  (fun A => eq_trans (congr1 (fun G => G A) hVarS)
    (measure_with_density_laws H _ A))
  (fun A => eq_trans (congr1 (fun G => G A) hVarT.1)
    (measure_with_density_laws H _ A))
  (fun A => eq_trans (congr1 (fun G => G A) hVarQ.1)
    (measure_with_density_laws H _ A))
  hc (@nu_hausdorff_decomposition_variation R h2 n m U hU S T Q hS hT hQ
    (nu%:R : R) hMT hMQ hc hSum) hAtS hW'.
have hSF : GIF S.
  exists KS; exact: rectifiable_current_is_integral_flat_supported hSK.
have hTF : GIF T.
  exists KT; exact: rectifiable_current_is_integral_flat_supported hTK.
have hAC : @nu_congruent R h2 n U hU nu m S T.
  have e : S - T = (nu%:R : R) *: Q.
    by rewrite hSum addrAC addrN add0r.
  exists KQ.
  rewrite e scaler_nat.
  exact: (@nu_flat_size_multiple R h2 n U hU KQ nu m Q
    (@rectifiable_current_is_integral_flat_supported R h2 n U hU KQ
      m Q hQK)).
have hMSNu : (@nu_mass R h2 n U hU nu m S < +oo)%E.
  exact: (le_lt_trans (@nu_mass_le_rect_mass R h2 n U hU nu KS m S hSK)
    hMS).
have hV := @nu_variation_congruence R h2 n U hU nu m S T
  hSF hTF hMSNu hAC.
rewrite hV (@hRepVariation T hT hRT).
exact hOrdinary.
Qed.
End NuHausdorffInequality.
