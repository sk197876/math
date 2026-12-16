(** OpenAI (2026), proof of Proposition 4.3.
    Sum the two signed estimates on one cell. *)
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
From OpenAI2026aer Require Import SeparationRestriction SeparationCount
  SeparationGroups ContactGroupTube NormalList ListMatching ConfigurationFibre
  DensityCount BorelJacobian.
From Federer Require Import NonnegativeSum.
From Federer Require Import CharacteristicBorel RealSubsetIntegralGraph
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUniqueness.
From Allard Require Import AllardLocalLimitStationary.
From OpenAI2026aer Require Import ContactGroupDomain ContactGroupIntegral
  WeightedImage RealIntegrals.
From OpenAI2026aer Require Import ContactGroupImage.
From Federer Require Import CompactSupportFunctionUP RadonCompactScalarIntegral
  CoveringFamilyUP MeasureBasic.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactGroupCharge ContactCombination
  ChartPullback InwardChartMass InwardAverage MassExcess CoordinateGradient.
From Federer Require Import RealExponentialUP RealExponentialSealed RealExponentialLaws
  EuclideanLebesgueDimensions EuclideanBallVolume CompactSupportFunctionUP.
From OpenAI2026aer Require Import ContactGroupAction ContactGroupSigned
  ContactSignedCentre InwardSignedWeight InwardCellCharts
  DilationMetric InwardSelection SelectionMeasure SelectionLaws SignedExcessRates.
From OpenAI2026aer Require Import ContactCellLaw.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GroupCell.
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
Local Notation bundle A := (@metric_subset R GB (pt @^-1` A)).
Variables (S U W : set X) (k : R).
Local Notation base := (S `&` W).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation q := (@federer1959_nearest_point R n (closure base)).
Hypotheses (tube : @aer_nearest_tube R n m S U k) (ow : open W).
Variable V : set (bundle U) -> \bar R.
Local Notation mu := (@local_varifold_weight R n m U V).
Local Notation carrier := (U `&` measure_support mu).
Variables (Xi : E -> J) (D : E -> H) (curved : bool) (P : E -> H).
Hypothesis geo : aer_selection_tube k S Xi D curved V P.
Variable O : bool -> set X.
Hypothesis patch : @aer_contact_group_patch R n m S U W V O.
Local Notation oo b := (@aer_contact_group_open R n m S U W V O patch b).
Local Notation incl b := (@aer_contact_group_inside R n m S U W V O patch b).
Local Notation L := (bundle U).
Local Notation L0 b := (bundle (O b)).
Local Notation pos := (fun z : L => pt (set_val z)).
Local Notation V0 b := (@allard_local_open_restrict R n m U (O b) V).
Local Notation mu0 b := (@local_varifold_weight R n m (O b) (V0 b)).
Local Notation B0 b := (@aer_contact_group_tube R n m S U W k tube ow
  (O b) (oo b) (incl b)).
Local Notation i b := (@aer_contact_group_embed R n m S U W (O b) (incl b)).
Local Notation F := (fun z : L => p (pos z)).
Local Notation F0 b := (fun z : L0 b => q (pt (set_val z))).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation proj f :=
  (measure_pushforward F (measure_with_density V (real_total_integrand f))).
Local Notation proj0 b f :=
  (measure_pushforward (F0 b) (measure_with_density (V0 b) (real_total_integrand f))).
Local Notation tilt := (aer_tube_tilt tube).
Local Notation tilt0 b := (aer_tube_tilt (B0 b)).
Local Notation wt := (@aer_tube_weight R n m S U Xi D curved).
Local Notation wt0 b := (@aer_tube_weight R n m base (O b) Xi D curved).
Local Notation nu := (measure_pushforward p mu).
Local Notation nu0 b := (measure_pushforward q (mu0 b)).
Local Notation tau A := ((proj tilt A + proj wt A)%E).
Local Notation tau0 b A := ((proj0 b (tilt0 b) A + proj0 b (wt0 b) A)%E).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation ob := (@metric_open_ball R Y).
Local Notation cb := (@metric_closed_ball R Y).
Variable W0 : set X.
Variables (A Q : set Y) (phi : E -> T) (psi : T -> E)
  (M0 : T -> Hom T E) (C0 : E -> Hom E T).
Hypotheses (chart : is_norm_coordinate_system GN GT S W0 A phi psi 2%N)
  (cq : compact Q) (qa : Q `<=` A)
  (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W0 y -> has_norm_differential N NT W0 phi y (C0 y))
  (dm : forall z, A z -> has_norm_differential NT N A psi z (M0 z)).
Variable K : set Y.
Hypotheses (ck : compact K) (kq : K `<=` Q) (kb : psi @` K `<=` base).
Local Notation area := (psi @` Q).
Local Notation coord r :=
  (measure_pushforward (phi : X -> Y) (measure_restrict r area)).
Local Notation probe := (@compactly_supported_continuous_functions R Y).
Local Notation back := (aer_chart_lift phi psi Q).
Local Notation back0 := (aer_chart_lift phi psi K).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation val0 := (@radon_value R Y).
Variable q0 : bool -> nat.
Local Notation mass b := (aer_mass_excess base (nu0 b) Ha ((q0 b)%:R:R)).
Variable A1 : set Y.
Hypotheses (chart1 : is_norm_coordinate_system GN GT base W A1 phi psi 2%N)
  (ka : K `<=` A1)
  (cm1 : norm_class GT GO A1 M0 1%N)
  (dc1 : forall y, W y -> has_norm_differential N NT W phi y (C0 y))
  (dm1 : forall z, A1 z -> has_norm_differential NT N A1 psi z (M0 z)).
Variables (A0 L0 L1 t0 r0 l : R).
Hypotheses (large : 5* l <= r0) (rl : r0 <= L0)
  (bounds : aer_base_metric_bounds A1 M0 K r0 A0 L0)
  (law : aer_patch_count_law n m k A0 L0 L1 t0)
  (ap : 0 < A0) (lp : 0 < l) (ln : 0 <= L1).
Variables (j Q0 : nat) (k1 kappa C t1 h zmax p0 : R).
Local Notation cell d := (@aer_contact_cell_law R n m k base A1 K phi psi M0 C0
  curved j W d k1 kappa C t1 h zmax p0).
Local Notation exp0 := (@RealExponential.exponential R).
Local Notation rate := (@aer_signed_rate R).
Local Notation loss := (@aer_inward_scalar_constant R m k A0 L1).
Local Notation c := (loss*(1+Q0%:R)).
Local Notation low := (A0^-1*euclidean_unit_ball_volume R m).
Local Notation bound e := ((5:R)^+m*(A0*(2*(L1*e)))).
Local Notation patch0 y s := (psi @` (ob y s)).
Let wrong (b : bool) := [set x | @aer_density_count R n m (O b) (V0 b) q P x
  <> ((q0 b)%:R)%:E].
Hypotheses (surface : @is_euclidean_submanifold R n m j base)
  (reg : norm_class GT GN A1 psi j) (cap : l <= p0)
  (signed : forall q1, (0 < q1 < Q0)%N -> cell q1)
  (sum : (q0 true + q0 false = Q0)%N)
  (proper : forall b, (0 < q0 b < Q0)%N).
Local Notation geom := (@aer_contact_group_geometry R n m S U W k tube ow V Xi D
  curved P geo O patch).
Variable far : set Y -> \bar R.
Local Notation action := (@aer_contact_combination R Y (coord nu) (coord Ha)
  (coord (proj tilt)) (coord (proj wt)) far Q0%:R C 0).

Local Lemma add_bounds (x y v : R) :
    x <= 2*v -> y <= 2*v -> x+y <= 4*v.
Proof. by lra. Qed.

(** Source for [aer_contact_group_cell]: blueprint
    eq:ct:group-budget-sum and eq:ct:child-parameter. Bound the
    energy of either group by the energy of the original patch.
    The original variation is used only in the common upper
    bound and is never split between the groups. *)
Theorem aer_contact_group_cell y (delta u t B : R) (w : Y -> R) :
    cb y (4*(5* l)) `<=` K -> NT y <= zmax ->
    delta <= 1/2 -> 0 <= u -> u/ l^+m <= t0 -> 2*bound (u/ l^+m) < low ->
    (tau (psi @` K) <= u%:E)%E ->
    (forall b, (Ha (patch0 y l `&` wrong b) <= delta%:E * Ha (patch0 y l))%E) ->
    (forall x, carrier x -> (psi @` A1) (p x) -> N (x-p x) <= h) ->
    t1 <= t -> (1+c)*u <= exp0 (-t)* l^+m ->
    (k1 = 0 \/ p0+h <= exp0 (-(kappa*t))) ->
    (forall q1, (0 < q1 < Q0)%N -> exp0 (-rate q1 t) <= B) ->
    aer_inward_signed_weight y l w ->
    (forall x, 3* l/4 <= mdist y x -> w x = 0) ->
    (forall x, ~ K x -> w x = 0) ->
    action w <= 4*(B*(exp0 (-t)* l^+m)).
Proof.
move=> room ny short un ut gap high many height start price physical rate0
  test edge out.
have [kw _] := aer_inward_signed_compact lp test.
have span x : `|w x| <= 1 by have /andP[nn span0] := aer_inward_signed_range test x; rewrite ger0_norm.
have [a [e [d [parts eqn]]]] := @aer_contact_group_action R n m S U W k tube ow V
  Xi D curved P geo O patch W0 A Q phi psi M0 C0 chart cq qa cm dc dm K ck kq kb
  q0 w Q0 C far sum kw span out.
have cp := aer_chart_compact_image chart ck (subset_trans kq qa).
have bp := closed_borel_set (compact_closed (@metric_hausdorff R X) cp).
have inc : patch0 y (4*(5* l)) `<=` psi @` K.
  by move=> _ [z hz <-]; exists z=> //; exact (room _ (ltW hz)).
have each b : 2*a b-e b-C*d b <= 2*(B*(exp0 (-t)* l^+m)).
  have [ma ie id] := parts b.
  have mt := (aer_selection_energy (B0 b) (geom b)).1.
  have en := @aer_contact_group_energy_bound R n m S U W k tube ow V
    Xi D curved P geo O patch (psi @` K) cp kb b (psi @` K) bp (@subset_refl _ _).
  have size := le_trans (measure_mono mt inc) (le_trans en high).
  have local0 := @aer_contact_group_height R n m S U W k tube V Xi D curved P geo
    (O b) (oo b) (incl b) (psi @` A1) h height.
  have side := proper b.
  have lower := @aer_contact_group_signed R n m k A0 L0 base (O b) (B0 b)
    Xi D curved (V0 b) P W A1 K phi psi M0 C0 (geom b) chart1 ck ka cm1 dc1 dm1
    L1 t0 r0 l ow large rl bounds law ap lp j (q0 b) Q0 k1 kappa C t1 h zmax p0
    surface reg cap (@signed _ side) y delta u t w (a b) (e b) (d b)
    room ny (ltnW (andP side).2) short ln un ut gap size (many b) local0 start
    price physical test edge ma ie id.
  apply: (le_trans lower); apply: (ler_wpM2l (ler0n R 2)).
  rewrite -mulrA; exact (ler_wpM2r (mulr_ge0
    (ltW (real_exponential_positive (@RealExponential.laws R) _))
    (ltW (exprn_gt0 m lp))) (rate0 _ side)).
by rewrite eqn; exact (add_bounds (each true) (each false)).
Qed.
End GroupCell.
