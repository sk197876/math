(** OpenAI (2026), proof of Proposition 4.3.
    Apply the lower multiplicity estimate on a single group. *)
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
  SelectionChart ChartRestriction InwardOpenSurface OpenTube TiltBlock ShapeTrace.
From Federer Require Import MeasureRestriction NormClassOneRestriction
  NormDifferentialLocal NormLinearDomainLaws NormBoundedLinearTopology
  NormMetric InnerNearestUP BorelRegularMeasureUP RadonMeasureUP.
From Allard Require Import AllardLocalIntegralDensity.
From Federer Require Import CoveringFamilyUP EuclideanBallVolume
  EuclideanLebesgueDimensions MeasureBasic NormDifferentialDirectional.
From OpenAI2026aer Require Import InwardScalarCells InwardSelection ChartVariation
  DilationChart DilationMetric DilationFamily DilationRoom SelectionBounds
  SelectionLaws DensityCount ContactGroupInteger.
From Federer Require Import RealExponentialUP RealExponentialSealed.
From OpenAI2026aer Require Import InwardSignedWeight InwardCellCharts
  ContactSignedCentre ContactShiftedEstimate ContactGroupVariation
  ChartPullback MassExcess SignedExcessRates.
From OpenAI2026aer Require Import ContactCellLaw.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GroupSigned.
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
Variables (k A0 L0 : R).
Local Notation M := ((2:R)^+m).
Local Notation K := (M*(1+M*k^+2)).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation R0 s := ((s^+m)^-1).
Local Notation bundle U := (@metric_subset R GB (pt @^-1` U)).
Local Notation point S := (@federer1959_nearest_point R n (closure S)).
Variables (S U : set X) (tube : @aer_nearest_tube R n m S U k)
  (Xi : E -> J) (D : E -> H) (curved : bool)
  (V : set (bundle U) -> \bar R) (P : E -> H).
Local Notation p := (point S).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation nu := (measure_pushforward p weight).
Local Notation count := (@aer_density_count R n m U V p P).
Local Notation F := (fun z : bundle U => p (pt (set_val z))).
Local Notation proj f := (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation ref := (@aer_tube_weight R n m S U Xi D curved).
Local Notation tau := (fun Z => (proj tilt Z + proj ref Z)%E).
Variables (W : set X) (A Q : set Y) (phi : E -> T) (psi : T -> E)
  (M0 : T -> Hom T E) (C0 : E -> Hom E T).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r (psi @` Q))).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Local Notation patch y r := (psi @` (ob y r)).
Local Notation ch y r := (aer_dilation_chart y r A M0 W phi psi C0).
Hypotheses (geo : aer_selection_tube k S Xi D curved V P)
  (chart : is_norm_coordinate_system GN GT S W A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A)
  (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z)).
Variables (L t0 r l : R).
Hypotheses (ow : open W) (large : 5* l <= r) (rl : r <= L0)
  (bounds : aer_base_metric_bounds A M0 Q r A0 L0)
  (law : aer_patch_count_law n m k A0 L0 L t0)
  (ap : 0 < A0) (lp : 0 < l).
Local Notation s := (5* l).
Local Notation low := (A0^-1*euclidean_unit_ball_volume R m).
Local Notation wide y := (patch y (4*s)).
Local Notation level := (fun (y : Y) (a : R) =>
  aer_selection_chart A0 L0 S (patch y a) (patch y (4*a)) a (ch y a)).
Local Notation picked y e q := (aer_selected_patch k A0 S V P (ch y s) s e L q).
Local Notation wrong q := [set x | count x <> ((q%:R)%:E)].
Local Notation bad y q := (patch y (4* l) `&` wrong q).
Local Notation bound e := ((5:R)^+m*(A0*(2*(L*e)))).
Local Notation cost q := (K+A0*((8+4*q%:R)*L)).


Local Notation loss := (@aer_inward_scalar_constant R m k A0 L).
Local Notation tv q rho := (aer_chart_variation S V Q phi psi q rho).
Variables (j q q0 : nat) (k1 kappa C t1 b zmax p0 : R).
Local Notation carrier := (U `&` measure_support weight).
Local Notation cell := (@aer_contact_cell_law R n m k S A Q phi psi M0 C0
  curved j W q k1 kappa C t1 b zmax p0).
Local Notation mass := (aer_mass_excess S nu Ha (q%:R:R)).
Local Notation back := (aer_chart_lift phi psi Q).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation rate := (@aer_signed_rate R).
Local Notation c := (loss*(1+q0%:R)).
Hypotheses (surface : @is_euclidean_submanifold R n m j S)
  (reg : norm_class GT GN A psi j) (cap : l <= p0) (signed : cell).

(** Source for [aer_contact_group_signed]: blueprint
    eq:ct:group-budget and eq:ct:child-parameter. Use the count
    on the concentric majority ball to estimate the variation
    on the fivefold enlarged ball. The signed test has a margin
    of a quarter of the cell radius. *)
Theorem aer_contact_group_signed (y : Y) (delta u t : R) (w : Y -> R) (a e d : R) :
    cb y (4*s) `<=` Q -> NT y <= zmax -> (q <= q0)%N ->
    delta <= 1/2 -> 0 <= L -> 0 <= u ->
    u/ l^+m <= t0 -> 2*bound (u/ l^+m) < low ->
    (tau (wide y) <= u%:E)%E ->
    (Ha (patch y l `&` wrong q) <= delta%:E * Ha (patch y l))%E ->
    (forall x, carrier x -> (psi @` A) (p x) -> N (x-p x) <= b) ->
    t1 <= t -> (1+c)*u <= exp0 (-t)* l^+m ->
    (k1 = 0 \/ p0+b <= exp0 (-(kappa*t))) ->
    aer_inward_signed_weight y l w ->
    (forall x, 3* l/4 <= mdist y x -> w x = 0) ->
    mass (back w) a -> int (proj tilt) (back w) e -> int (proj ref) (back w) d ->
    2*a-e-C*d <= 2*(exp0 (-rate q t)*exp0 (-t)* l^+m).
Proof.
move=> room ny qle short ln un ut gap high many height start price physical
  test off ma ie id.
have [rho [var charge]] := @aer_contact_group_variation R n m k A0 L0 S U tube Xi D
  curved V P W A Q phi psi M0 C0 geo chart cq qa cm dc dm L t0 r l ow large rl
  bounds law ap lp y q q0 delta u room qle short ln un ut gap high many.
have sub : ob y s `<=` Q.
  move=> x near; apply: room; apply: (le_trans (ltW near)).
  exact (ler_peMl (mulr_ge0 (ler0n R 5) (ltW lp)) (ltac:(by rewrite ler1n) : (1:R) <= 4)).
exact (@signed U tube Xi D V P geo chart cq qa cm dc dm surface reg y l lp cap ny
  sub height rho w a e d u c var test off charge high ma ie id t start price physical).
Qed.
End GroupSigned.
