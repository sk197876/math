(** OpenAI (2026), proof of Proposition 4.3.
    Specialisation to the centred lower-count induction. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity NormCoordinateSystemUP
  EuclideanHomOperator EuclideanLinearJacobian MetricClosedBalls EuclideanClosedBallCompact
  TangentConeUP MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardLocalVarifolds AllardCompactnessStatement AllardLocalVarifoldOpenRestriction.
From Federer Require Import BorelFunctionBasic.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral ReferenceWeight
  SelectionChart CompactCoordinates CoordinateGradient ContactFarBundle
  SelectionMeasure ChartPullback HeightCoordinates NormalList ContactFarOpen
  ContactFarIntegral ContactFarChart.
From Federer Require Import MeasureRestriction RadonCompactCoverCountablyMeasurable
  CountablyMeasurableUP BorelRegularMeasureUP RadonMeasureUP.
From Allard Require Import AllardLocalLimitStationary AllardRadonMeasures
  AllardWeakTopology.
From Federer Require Import MeasureDensityUP MeasureDensityNullSets MeasureBasic
  MeasureAlmostBasic RadonSupport RadonCompactScalarIntegral
  RadonBorelRegularity CompactSupportFunctionUP.
From Federer Require Import CoveringFamilyUP MeasureBinaryAddition.
From OpenAI2026aer Require Import ContactFarHeight ContactSmallRoom
  ContactCombination TotalVariation ChartVariation InwardSignedWeight.
From OpenAI2026aer Require Import ContactGroupDomain ContactGroupCoordinates
  SeparationRestriction SeparationCount SeparationGroups ConfigurationFibre
  DensityCount ListMatching.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  EuclideanLebesgueDimensions EuclideanBallVolume CompactSupportFunctionUP.
From OpenAI2026aer Require Import ContactGroupCell ContactSmallLocal
  ContactSignedCentre InwardSignedWeight InwardCellCharts
  DilationMetric InwardSelection SelectionMeasure SelectionLaws SignedExcessRates
  ChartRestriction.
From OpenAI2026aer Require Import SeparationScale ContactSmallThreshold
  ContactSmallTest ContactSmallEnergy ContactSmallCell.
From OpenAI2026aer Require Import BaseDilation SeparationEnvelope SeparationDepth
  SeparationLineage SeparationDilation ContactSmallNode ContactSmallDilation ContactSmallTransfer.
From OpenAI2026aer Require Import ContactCellCentre ContactSmallScaled.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmallCentred.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R n).
Local Notation H := (Hom E E).
Local Notation J := (Hom E H).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation line := (real_line_metric R).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Variable k : R.
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Variables (S U : set X) (tube : @aer_nearest_tube R n m S U k)
  (Xi : E -> J) (D : E -> H) (curved : bool)
  (V : set (bundle U) -> \bar R) (P : E -> H).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D curved).
Variables (W : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q))).
Hypotheses (geo : aer_selection_tube k S Xi D curved V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A).
Local Notation carrier := (U `&` measure_support weight).

Local Notation nu := (measure_pushforward p weight).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Variables (y0 : T) (l0 : R) (Z1 : set Y).
Local Notation dil := (aer_base_dilation y0 l0).
Local Notation inv := (aer_base_inverse y0 l0).
Local Notation push u := (measure_pushforward (inv : Y -> Y) u).
Local Notation scale := ((l0^+m)^-1).
Hypotheses (lp : 0 < l0) (inside : dil @` Z1 `<=` Q).
Variables (x : Y) (r : R).
Local Notation big0 := (cb x (4*r)).
Local Notation D0 := (ob x (2*r)).
Local Notation patch B := ((fun y => psi (dil y)) @` B).
Variables (d : nat) (W1 Z : set X) (Z0 : E -> Hom E (R_n R d))
  (DZ : E -> Hom E (Hom E (R_n R d))) (J0 : R).
Hypothesis frame : aer_selection_frame S curved W1 Z0 DZ J0 Z.
Variables (q : nat) (qp : (0 < q)%N) (a : 'I_q -> R_n R d) (t : R).
Local Notation g := (aer_height_coordinates S Z0).
Local Notation dist x := (aer_list_distance qp a (g x)).

Local Notation far := (@aer_contact_far_measure R n m k S U tube V
  Q phi psi d Z0 q qp a t).
Local Notation Ha := (@hausdorff_measure R X m).
Variables (label : 'I_q -> bool) (s delta : R).
Let l := r/64.
Local Notation cell y := (patch (ob y l)).
Local Notation maj := (@aer_majority_configuration R n m U V p P d q g Ha).
Local Notation near := (forall w, carrier w -> (patch D0) (p w) -> dist w <= s).
Local Notation many := (forall y, mdist x y <= r ->
  exists (v : 'I_q -> R_n R d) (e f : R),
    [ /\ maj (cell y) v e delta, aer_matches v a f & e+f <= s ]).
Hypotheses (sp : 0 < s) (sep : @aer_separated_groups R d q a label s)
  (close : near) (local0 : many).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Variables (M0 : T -> Hom T E) (C0 : E -> Hom E T).
Hypotheses (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z)).
Variables (A0 L0 L1 t0 r0 : R).
Hypotheses (large : 5*(l0*r/64) <= r0) (rl : r0 <= L0)
  (bounds : aer_base_metric_bounds A M0 Q r0 A0 L0)
  (law : aer_patch_count_law n m k A0 L0 L1 t0)
  (ap : 0 < A0) (ln : 0 <= L1).
Variables (j : nat) (k1 kappa C t1 h zmax : R).
Local Notation charts := (@aer_inward_signed_charts R n m S Q psi M0 j k1 zmax).
Local Notation centre u := (@aer_contact_signed_centre R n m curved j u k1 kappa C t1).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation loss := (@aer_inward_scalar_constant R m k A0 L1).
Local Notation c := (loss*(1+q%:R)).
Hypotheses (surface : @is_euclidean_submanifold R n m j S)
  (reg : norm_class GT GN A psi j) (sys : charts)
  (kk : k <= k1) (hn : 0 <= h) (small : 2*k1*h < 1)
  (signed : forall q1, (0 < q1 < q)%N -> centre q1)
  (radial : NT (dil x)+l0*r <= zmax) (short : delta <= 1/2)
  (height : forall z, carrier z -> (patch D0) (p z) -> N (z-p z) <= h).
Local Notation action := (@aer_contact_combination R Y
  (push (coord nu)) (push (coord Ha)) (push (coord (proj tilt)))
  (push (coord (proj ref))) (push far) q%:R C).
Local Notation L := (@RealExponential.logarithm R).
Local Notation b := (@aer_separation_scale R q.-1).
Local Notation eta v := (exp0 (-((L v)^+3))).
Local Notation A1 := (@aer_contact_small_loss R m (1+c)).
Variables (rho sigma : set Y -> \bar R) (D1 v : R).
Hypothesis tv : forall B0, sigma B0 = rho (dil @` B0).
Local Notation norm := (@aer_contact_total R Y sigma (push (coord (proj tilt)))
  (push (coord (proj ref)))).
Local Notation bill := ((scale%:E * norm big0)%E).
Local Notation test := (@aer_inward_signed_weight R Y x r).
Local Notation scales := (@aer_contact_small_scales R m q A0 L1 t0 t1 D1 (1+c) v).
Hypotheses (var : aer_chart_variation S V Q phi psi q rho)
  (ready : scales) (st : s <= t) (kn : 0 <= kappa)
  (physical : k1 = 0 \/ l0*r+h <= exp0 (-(kappa*v))).

(** Source for [aer_contact_small_centred]: blueprint
    eq:ct:child-parameter and eq:ct:node-conclusion. In this
    form the physical scale is the node radius. Each smaller
    multiplicity is estimated in the chart of its own cell. *)
Theorem aer_contact_small_centred (c0 e : R) :
    0 < r -> big0 `<=` Z1 -> 0 <= D1 -> e <= exp0 (-(2*b v)) ->
    (bill <= (D1*r^+m*e)%:E)%E ->
    forall w, test w ->
      scale * action c0 w <= A1 * eta v * (fine bill + exp0 (-v)*r^+m).
Proof.
have cells := @aer_contact_cell_family_centred R n m k S A Q phi psi M0 C0
  curved j k1 kappa C t1 h zmax (l0*r) q kk hn small sys signed.
exact (@aer_contact_small_scaled R n m k S U tube Xi D curved V P W A Q phi psi
  geo chart cq qa y0 l0 Z1 lp inside x r d W1 Z Z0 DZ J0 frame q qp a t
  label s delta sp sep close local0 M0 C0 cm dc dm A0 L0 L1 t0 r0 large rl
  bounds law ap ln j k1 kappa C t1 h zmax (l0*r) surface reg (lexx _) cells
  radial short height rho sigma D1 v tv var ready st kn physical c0 e).
Qed.
End SmallCentred.
