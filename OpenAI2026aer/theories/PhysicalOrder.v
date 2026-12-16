(** OpenAI (2026), Lemma 2.7. Projected mass over a subset
    of a ball on the surface, in physical units. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormRegularity HilbertFormCompactness
  FiniteNormEquivalence EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureUP MeasureBasic MeasureIntegralUP MeasureAlmostUP SummableRealFunctionUP
  CompactSupportFunctionUP RadonMeasureUP RadonCompactScalarIntegral.
From CalderonZygmund1952 Require Import CompactPartial.
From Federer Require Import FiniteDensityIntegralTransformation CountablyMeasurableBasic
  MeasureDensityUP MeasureDensity RealFiniteDensityIntegral MeasureIntegralGraphEquivalence
  PartialFunctionUP MeasureSubsetIntegral RealSubsetIntegralGraph SummableDensityMass
  MeasureAlmostBasic.
From OpenAI2026aer Require Import PotentialMeasure PotentialSigned PotentialDensity
  PotentialGradient PotentialWeakSum CountMeasure CountAction CountPotential
  PotentialProfile GradientRow GradientData CountGradient CountVariation CountConclusion ScalarArea ScalarTests CountBall ScalarVolume.
From Federer Require Import BorelContinuousRegion.
From Federer Require Import RealTotalCharacteristicBounds CharacteristicFunctionUP
  CharacteristicFunctionSealed MeasureCharacteristicIntegral EuclideanClosedBallCompact
  RadonBorelRegularity BorelRegularMeasureUP.
From Federer Require Import RealMetricBackground BorelFunctionUP BorelFunctionBasic
  BorelFiniteRealProduct TopologicalBorel NormClassZeroTopology ScalarSignBorel
  EuclideanDistributionMeasureContext MeasureIntegralUniqueness.

From Federer Require Import BVCurveMeasurable BorelMeasureAgreement EuclideanLebesgueCompactInner
  StieltjesDaniellIntegral PartialZeroExtension BorelFamilyBasic.
From OpenAI2026aer Require Import RealIntegrals.

From Federer Require Import TensorUP Hom Bilinear InnerProductUP
  EuclideanHomOperator EuclideanLinearJacobian EuclideanLinearMaps NormCoordinateSystemUP
  ContinuousOperatorUP NormOperatorNormUP NormRegularityOperations
  SmoothCompactSet InnerNormTopologyAdapters MetricSubsetBackground.
From Federer Require Import MeasureRestriction MeasurePushforward RestrictedIntegralIdentity
  CompactFiniteMeasurePushforward StructureEuclideanFiniteRadon
  ClassOneCompactGlobalLipschitzRepresentative.
From OpenAI2026aer Require Import BundleCut CoordinateTest CoordinateGradient.

From Federer Require Import EuclideanClosedSupportTubeNorm.

From Federer Require Import HausdorffMeasure HausdorffClosedCoverAgreement.
From OpenAI2026aer Require Import CoordinateMass ReferenceDensity ReferencePatch CompactCoordinates.

From Federer Require Import NormRegularityOperations ScalarNormalizationRegularity
  MeasureScaleBorelRegular MeasureScaleIntegral.
From OpenAI2026aer Require Import ReferenceArea ScalarScale ScaledPatch ScalarVolume
  ScalarSelection SelectedOrder MajorityVolume.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PhysicalOrder.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation H := (Hom E V).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hA).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation ON := (@euclidean_operator_norm R m n).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation J := (@euclidean_linear_jacobian R m n m).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Local Notation OI := (@euclidean_operator_norm R n m).
Local Notation GI := (@euclidean_operator_norm_is_norm R n m).
Local Notation op d s := (continuous_operator_norm_laws
  (@euclidean_hom_operator_space R d s)).
Variables (S W : set Y) (A : set X) (phi : V -> E) (psi : E -> V).
Hypothesis chart : is_norm_coordinate_system GV GN S W A phi psi 2%N.
Variable P : set X.
Hypotheses (cp : compact P) (pa : P `<=` A).
Local Notation D := (psi @` P).
Variables (C : V -> Hom V E) (M : E -> H).
Hypotheses (cm : norm_class GN GO A M 1%N)
  (dc : forall y, W y -> has_norm_differential NV N W phi y (C y))
  (dm : forall x, A x -> has_norm_differential N NV A psi x (M x)).
Local Notation line := (real_line_metric R).
Local Notation a := (fun x => J (M x)).
Local Notation h := (aer_reference_weight P a).
Local Notation Ha := (@hausdorff_measure R Y m).
Local Notation mh := (@hausdorff_measure_is_measure R Y m).
Local Notation bh := (@hausdorff_measure_borel_regular R Y m).
Local Notation vol := (@euclidean_lebesgue_measure R m).
Local Notation wt f := (measure_with_density vol (real_total_integrand f)).
Local Notation mu := (measure_pushforward (phi : Y -> X) (measure_restrict Ha D)).
Local Notation outer := [set x : X | N x < 4].
Variable nu : set Y -> \bar R.
Local Notation rho := (measure_pushforward (phi : Y -> X) (measure_restrict nu D)).
Variables (s A0 delta d B0 J0 w : R) (q : nat).
Local Notation c := ((s^+m)^-1).
Local Notation scaled := (measure_scale c mu).
Local Notation prj := (measure_scale c rho).
Local Notation err := ((J0+A0*((8+4*q%:R)*B0))*d).
Local Notation unit := [set x : X | N x < 1].
Local Notation patch := (psi @` unit).
Hypotheses (op : outer `<=` P) (sp : 0 < s) (qp : (0 < q)%N).
Variables (mn : is_measure prj) (rn : is_radon_measure prj)
  (mm : is_measure scaled) (rm : is_radon_measure scaled).
Variable count : X -> \bar R.
Hypothesis sel : aer_ball_selection (fun x => c*a x) mn rn mm rm count A0 delta d B0 J0 w q.

(** Source for [aer_physical_order_set]: blueprint lt:config,
    all support points. Compute the image of the preimage
    restricted to the inner ball. *)
Lemma aer_physical_order_set (Z : set Y) :
  Z `<=` patch ->
  psi @` (P `&` (unit `&` (psi @^-1` Z))) = Z.
Proof.
move=> sub; apply/seteqP; split; first by move=> y [x [_ [_ zx]] <-].
move=> y zy; have [x ux hx] := sub y zy.
have px : P x by apply: (@op x); apply: (lt_trans ux); rewrite ltr1n.
exists x; last exact hx.
split; first exact px.
split; first exact ux.
by change (Z (psi x)); rewrite hx.
Qed.

(** Source for [aer_physical_order]: blueprint lt:config,
    estimate of the mass over the exceptional fibres. Multiply
    the two measures by the physical volume scale. *)
Theorem aer_physical_order (Z : set Y) :
  Z `<=` patch ->
  (nu Z <= (q%:R:R)%:E * Ha Z + (s^+m*err)%:E)%E.
Proof.
move=> sub.
have rp := exprn_gt0 m sp.
have ip : 0 < c by rewrite invr_gt0.
have fd := aer_reference_area_finite chart cp pa cm dc dm.
have [me _ fm _] := aer_compact_coordinate_measure chart cp pa mh bh fd.
have fin := (measure_scale_finite me ip setT).2 fm.
have hi := (aer_selected_order qp fin sel (@subIsetl X unit (psi @^-1` Z))).1.
rewrite /measure_scale (aer_compact_coordinate_mass chart pa)
  (aer_compact_coordinate_mass chart pa) (aer_physical_order_set sub) in hi.
have rn0 : (0 <= (s^+m)%:E)%E by rewrite lee_fin ltW.
rewrite muleCA in hi.
have cmp := lee_wpmul2l rn0 hi.
rewrite muleDr in cmp.
rewrite !muleA -EFinM (mulfV (lt0r_neq0 rp)) !mul1e -EFinM in cmp.
  exact cmp.
  by [].
by rewrite fin_num_adde_defl.
Qed.
Local Notation omega := (euclidean_unit_ball_volume R m).
Hypotheses (ap : 0 < A0) (density : forall x, outer x -> A0^-1 <= c*a x <= A0).

(** Source for [aer_physical_volume]: blueprint lt:config,
    eq:st:scaled-volume. Both inequalities concern the surface
    measure of the same image, including the factor s^m. *)
Lemma aer_physical_volume :
  exists v : R, Ha patch = (s^+m*v)%:E /\ A0^-1*omega <= v <= A0*omega.
Proof.
have rp := exprn_gt0 m sp.
have ip : 0 < c by rewrite invr_gt0.
have [me0 re0 ref _] := aer_scaled_reference chart cp pa cm dc dm ip op.
have [_ [v [eq lo]]] := aer_majority_volume me0 re0 ref ap density.
have sub : unit `<=` [set x : X | N x < 2] by move=> x ux; apply: (lt_trans ux); rewrite ltr1n.
have vt : (vol unit <= omega%:E)%E by rewrite (euclidean_unit_ball_volumeE R m).1.
have high x hx := (andP (@density x (aer_scalar_ball_inclusion hx))).2.
have hi := aer_scalar_upper_volume me0 re0 ref ap high sub vt.
exists v; split; last by rewrite lo; rewrite eq lee_fin in hi.
have pu : P `&` unit = unit.
  apply/seteqP; split; first exact (@subIsetr X P unit).
  move=> x ux; split=> //; apply: (@op x); apply: (lt_trans ux); by rewrite ltr1n.
rewrite /measure_scale (aer_compact_coordinate_mass chart pa) pu in eq.
by rewrite EFinM -eq muleA -EFinM (mulfV (lt0r_neq0 rp)) mul1e.
Qed.

(** Source for [aer_physical_mass]: blueprint lt:config,
    all support points. Apply the set estimate to a portion
    of the unit ball of relative surface measure at most h. *)
Lemma aer_physical_mass (Z : set Y) (h0 : R) :
  Z `<=` patch -> 0 <= h0 -> (Ha Z <= h0%:E * Ha patch)%E ->
  (nu Z <= (s^+m*(q%:R*h0*(A0*omega)+err))%:E)%E.
Proof.
move=> sub hn hz.
have [v [eq /andP[_ hi]]] := aer_physical_volume.
rewrite eq -EFinM in hz.
have qn : (0 <= (q%:R:R)%:E)%E by rewrite lee_fin ler0n.
apply: (le_trans (aer_physical_order sub)).
apply: (le_trans (leeD (lee_wpmul2l qn hz) (lexx _))).
rewrite -EFinM -EFinD lee_fin [X in X <= _](_ : _ = s^+m*(q%:R*h0*v+err)); last by ring.
apply: ler_wpM2l; first exact (ltW (exprn_gt0 m sp)).
rewrite lerD2r; apply: ler_wpM2l=> //.
by rewrite mulr_ge0 // ler0n.
Qed.
End PhysicalOrder.
