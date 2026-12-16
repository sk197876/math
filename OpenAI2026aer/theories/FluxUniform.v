(** OpenAI (2026), Lemma 6.2. The power of the threshold. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward MeasureRestriction
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart ChartPullback CoordinateGradient MassExcess InwardSignedWeight
  InwardSignedEstimate InwardHigher ChartVariation.
From Federer Require Import EuclideanRectangularAdjoint NormalConeUP InnerConvex CoveringFamilyUP.

From OpenAI2026aer Require Import InwardSignedCentre ContactInterior
  ContactCombination ContactFarHeight InwardSignedWeight NearHitRates
  SeparationGroups SeparationScale HeightCoordinates ConfigurationFibre.
From Federer Require Import MetricClosedBalls RealExponentialUP RealExponentialSealed
  RealPower.
From mathcomp Require Import finmap cardinality.

From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From Federer Require Import RealMetricBackground StieltjesDistributionFunction.
From OpenAI2026aer Require Import BaseDilation ContactPlacement ContactWeight
  ContactGaussian ContactHeatKernel ContactBorelSource ContactTransfer
  GaussianCutoff ExcessWitness ExcessRun FluxWindow FluxPlacement GridReverse FluxRun FluxBandPrices FluxPhysical FluxBandControl FluxArea FluxPatchRoom
  FluxRadius ExcessProjection ContactMassOrder ChartCoordinates SelectionLaws
  FixedChartConfiguration DilationRoom DilationMetric ContactBad ContactMetric
  TotalVariation MassVariation InwardSelection SeparationGeometry SeparationRooms
  SeparationCoordinateTransport SeparationIsomorphism SeparationDilation FluxBandPlan
  FluxMomentScale FluxExponent FluxAtChart ScaledVariation SeparationNumerical
  SeparationInduction SeparationAccuracy.
From Federer Require Import EuclideanBallVolume RealExponentialLaws
  NormOperatorNormUP ContinuousOperatorUP InnerNormInequalities MeasureRestriction
  EuclideanRectangularAdjoint NormDifferentialLocal.
From OpenAI2026aer Require Import ContactCellLaw ContactCellInterior ContactSmallTest
  ContactSmallThreshold ContactSmallScaled ContactInteriorUniform SeparationTransportRule.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FluxUniform.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Local Notation Z0 := (R_n R (n-m)%N).
Local Notation hZ := (@euclidean_inner_productP R (n-m)%N).
Local Notation BZ := (@euclidean_inner_product R (n-m)%N).
Local Notation NZ := (inner_norm hZ).
Local Notation ZV := (Hom Z0 E).
Local Notation oz := (@euclidean_operator_norm R (n-m)%N n).
Local Notation gz := (@euclidean_operator_norm_is_norm R (n-m)%N n).
Local Notation adj := (@euclidean_rectangular_adjoint R (n-m)%N n).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Local Notation cls := (@aer_inward_derivatives R T E NT N GT GN).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation ob := (@metric_open_ball R Y).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).
Local Notation log0 := (@RealExponential.logarithm R).
Local Notation mid := (@aer_contact_midpoint R m (16*1)).
Local Notation shift := (@aer_contact_displacement R m 0 1).
Local Notation avg := (@aer_contact_average R m (@aer_contact_gaussian R m (16*1))).
Local Notation val0 := (@radon_value R Y).
Local Notation d0 := (n-m)%N.

Local Notation h0 := ((1:R)/128).
Local Notation vol := (@euclidean_unit_ball_volume R m).
Local Notation laws := (@RealExponential.laws R).
Local Notation height := (m%:R*40:R).
Local Notation A1 := (80*(height+1)).
Variables (curved : bool) (j q : nat) (qp : (0 < q)%N) (k K1 L2 : R).
Local Notation goal := (@aer_flux_physical R n m curved j q k K1 L2).

(** Source for [aer_flux_degree]: blueprint eq:pk:cube-range.
    The integer n0 dominates the exponent in the
    dilation estimate and the dimension. *)
Local Lemma aer_flux_degree :
    exists n0 : nat, [ /\ (1 <= n0)%N, (m <= n0)%N & K1-2+m%:R <= n0%:R ].
Proof.
pose a := Num.max 1 (Num.max (m%:R:R) (K1-2+m%:R)).
have pos : 0 <= a by rewrite /a le_max ler01.
exists (Num.Def.archi_bound a).
have bound := ltW (archi_boundP pos).
rewrite /a !ge_max in bound.
move/andP: bound=> [h /andP[u v]].
by split=> //; rewrite -(ler_nat R).
Qed.

(** Source for [aer_lemma_6_2]: blueprint pk:reverse.
    Fix the power for the dense cubes before choosing
    eps. The lower bound on B absorbs the price of
    comparing the Gaussian on a single enlarged ball. *)
Theorem aer_lemma_6_2 :
    (0 < m <= n)%N -> (2 <= j)%N ->
    0 <= k -> (curved = false -> k = 0) -> 0 < L2 ->
    exists k0, forall eps, 0 < eps <= 1 ->
      exists b, 1 < b /\ goal k0 eps b.
Proof.
move=> md jp kn flat l2.
have [A0 [a2 metric]] := @aer_contact_base_metric R m n.
have ap := lt_le_trans (ltr0n R 2) a2.
have [B0 [t0 [bn tp patch]]] := @aer_patch_count_constants R n m k A0 A0 md kn ap ap.
have [Cp [Cb choose]] := aer_lemma_2_7_chart d0 qp md kn ap ap
  (mulr_ge0 (ler0n R 2) kn) (divr_gt0 (ltr01 : (0:R) < 1) (ltr0n R 128)) (ler0n R 100).
have dp : 0 < (1:R)/2 := divr_gt0 ltr01 (ltr0n R 2).
have [C1 [tc [c1 tcp cfg]]] := choose _ dp.
have [p0 [range lim]] := @aer_flux_moment_range R m.
pose i := Num.Def.archi_bound (40* A1^+2).
have rate : 40* A1^+2 <= i%:R :=
  ltW (archi_boundP (mulr_ge0 (ler0n R 40) (sqr_ge0 A1))).
have [i1 jump] := @aer_flux_exponent R p0 ((i.+1+5)*7)%N (andP range).1.
have [i2 [n1 mn deg]] := aer_flux_degree.
exists (i1+i1+10+4+2)%N => eps ep.
pose low := A0^-1* vol.
pose top := A0* vol.
pose loss := 2^+m*(1+2^+m* k^+2)+A0*(8* B0).
have rp : 0 < low by rewrite /low mulr_gt0 ?invr_gt0 ?ap //; exact (euclidean_unit_ball_volumeE R m).2.
have [b [b1 plan]] := @aer_flux_band_plan R m q low top loss C1 (Cp p0)
  t0 tc K1 L2 i2 i1 rp tp tcp n1 mn eps ep.
exists b; split=> //.
exact (@aer_flux_at_chart R n m curved j q qp k K1 L2 A0 B0 t0 C1 tc Cp Cb
  i i1 i2 p0 eps b jp kn flat a2 bn l2 range lim rate jump deg patch cfg plan metric).
Qed.
End FluxUniform.
