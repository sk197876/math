(** OpenAI (2026), Lemma 2.1(3), blueprint lt:monotonicity.
    Apply stationarity to the radial field multiplied by u. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import Bilinear Hom RealNormUP NormDifferentialUP NormHigherCurveDerivativeUP
  NormDifferentialLinear NormDifferentialLocal NormDifferentialDirectional
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialArithmetic
  ContinuousMultilinearUP ContinuousMultilinearSealed ScalarUnitCutoffUP
  ScalarUnitCutoffSealed ScalarUnitCutoffSmooth ScalarClassZeroMeasurable
  RealCurveDerivativeUP RealCurveDerivativeLaws RealCurvePolynomialDerivatives
  RealCurveDerivativeAlgebra RealMetricBackground NormMetric NormMetricScaleContinuity
  RealOpenIntervals NormDifferentialLocalMaximum ScalarCoefficients.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile.
From OpenAI2026aer Require Import InwardCalculus.

From Federer Require Import TensorUP ProductInnerDifferential NormBilinearDifferentialAlgebra Hom InnerMetric InnerNorm InnerNormInequalities
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  InnerProductUP InnerProductLaws NormDifferentialBilinearProduct
  NormDifferentialSubtraction NormDifferentialFiniteCalculus
  NormRegularityBilinear NormBoundedBilinearUP NormDifferentialScalarProduct
  NormDifferentialLocal
  NormBoundedLinearTopology MetricClosedBalls CoveringFamilyUP EuclideanClosedBallCompact.
From OpenAI2026aer Require Import MeanCutoff MeanPrimitive RadiusSquare.
From Federer Require Import InnerNormTopologyAdapters.

From Federer Require Import MetricSubsetBackground FiniteCoordinates HomInner
  HomInnerCoordinates SmoothCompactSet EuclideanClosedSupportTubeNorm NormRegularityBilinear
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic SummableIncreasingLimits LatticeL1ApproximationLaws.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardOrthogonalProjectors AllardFirstVariation AllardFirstVariationScalarProduct
  AllardLocalVarifolds AllardLocalFirstVariation AllardRadialTranslation
  AllardLocalVarifoldSimilarity AllardCompactnessStatement.
From MK2 Require Import HeightClassOneStationarity.
From OpenAI2026aer Require Import StationaryTests.

From Federer Require Import NormClassZeroTopology ScalarNormExtendedEmbedding
  EuclideanDistributionMeasureContext InnerNormedTopology RadonBorelRegularity
  MeasureSupport TopologicalProductMaps FiniteInnerPairingMeasurable.
From Allard Require Import AllardLocalLimitStationary AllardImageVarifoldMaps.
From OpenAI2026aer Require Import ProjectionMass BundleIntegrals BorelJacobian VariationContinuity.
From OpenAI2026aer Require Import WeightedStationarity BundleCut.
From Federer Require Import DifferentialGradientUP StieltjesDistributionFunction.

From Federer Require Import NormClassOneActualField NormClassOneRestriction.
From OpenAI2026aer Require Import RadialProjection WeakSubharmonic RadialMeanTest.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialMeanIdentity.
Variable R : realType.
Local Notation line := (real_line_metric R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GA := (scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).
Local Notation D := (@has_real_curve_derivative R).
Variable n : nat.
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation B := (@euclidean_inner_product R n).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation Id := (hom_of_linear (linear_id E)).
Local Notation H := (Hom E R^o).
Variable m : nat.
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation GB := (grassmann_bundle R n m).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation T := (fun z : L => (set_val (inc z).2 : Hom E E)).
Variable V : set L -> \bar R.
Local Notation var0 := (@allard_local_total_first_variation R n m U V U = 0%E).
Local Notation int a b := (is_measure_integral V (real_total_integrand a) b%:E).

Variables (p : X) (r : R).
Local Notation W := (metric_open_ball p r).
Local Notation cut := (@aer_bundle_cut R n m U W).
Local Notation j := (fun x : X => x-p).
Local Notation sq := (fun x : X => N (j x)^+2).
Local Notation P := (fun z : L => (inc z).2).
Variables (u : E -> R) (Du : E -> H) (g : E -> E).
Hypotheses (du : is_norm_class_one_field N abs W u Du)
  (grad : forall x, W x -> is_differential_gradient B (Du x) (g x)).
Local Notation radial := (fun x => u x *: j x).
Local Notation Dg := (fun x => scalar_vector_product_linear_term (u x) (j x) (Du x) Id).

(** Source for [aer_mean_radial_field]: blueprint lt:monotonicity,
    following eq:lt:mon:derivative. *)
Lemma aer_mean_radial_field :
  is_norm_class_one_field N N W radial Dg.
Proof.
have cu := (@norm_class_firstP R E R^o N abs GN GA W u).2 (ex_intro _ Du du).
have [cj dj] := @aer_displacement_smooth R n p.
have cj1 := @norm_class_open_restriction R E E N N GN GN setT W j 1
  (fun _ _ => I) (@aer_ball_interior R n p r) (cj 1%N).
have cv := norm_class_scalar_product cu cj1.
apply: (@norm_class_one_actual_field R E E N N GN GN W radial Dg
  ((@norm_class_firstP R E E N N GN GN W radial).1 cv))=> x wx.
exact: (norm_differential_scalar_product GN GN (norm_class_one_differential du wx)
  (@norm_differential_restrict R E E N N setT W j x Id
    (fun _ _ => I) (@aer_ball_interior R n p r x wx) (dj x))).
Qed.

(** Source for [aer_mean_radial_trace]: blueprint lt:monotonicity,
    the trace calculation preceding eq:lt:mon:identity. *)
Lemma aer_mean_radial_trace (z : L) :
  W (pos z) -> IP (Dg (pos z)) (T z) =
    u (pos z) * m%:R + B (j (pos z)) (T z (g (pos z))).
Proof.
move=> wz.
have pair := @allard_first_variation_scalar_product_integrand R n m
  u j Du (fun _ => Id) (inc z).
change (IP (Dg (pos z)) (T z) = u (pos z) * IP Id (T z) +
  Du (pos z) (T z (j (pos z)))) in pair.
have proj := projection_grassmannP (P z).
by rewrite pair (allard_2_3_3 proj).1 (@grad _ wz) (orthogonal_projector_symmetric proj).
Qed.
Hypotheses (ou : open U) (var : allard_local_varifold V) (stationary : var0)
  (wu : W `<=` U) (r0 : 0 < r)
  (weak : @aer_weak_subharmonic R n m U V W g).
Variables (a beta : R) (f df : R -> R) (c : R).
Hypotheses (profile : aer_mean_cutoff a (beta^+2) f df)
  (bh : 0 < beta < 1) (c0 : 0 < c) (cr : 1 <= c*r^+2).
Local Notation w := (fun x => f (c*sq x)).
Local Notation rate := (fun x => df (c*sq x)).
Local Notation proj z := (B (j (pos z)) (T z (j (pos z)))).

(** Source for [aer_mean_radial_identity]: blueprint lt:monotonicity,
    eq:lt:mon:identity. The gradient term cancels against the
    weak test. Its integral with the opposite sign is nonpositive. *)
Theorem aer_mean_radial_identity :
  exists b : R, int (cut (fun z => u (pos z) *
    (m%:R*w (pos z) + 2*(rate (pos z)*c)*proj z))) b /\ b <= 0.
Proof.
pose K := metric_closed_ball p (beta*r).
have [ck kw far] := @aer_mean_test_support R n p r r0 c c0 beta bh cr.
have [phi [A [smooth field posphi outphi rule]]] :=
  @aer_mean_test_exists R n p r r0 a (beta^+2) f df c profile c0.
have off x (wx : W x) (out : ~ K x) := outphi _ wx (far _ out).
have [b [ib small]] := @weak K phi A ck kw smooth field posphi off.
have [_ [Dw [reg dw]]] := @aer_radius_cutoff R n p f df c (aer_mean_profile profile).
have sw := @norm_class_one_field_open_restriction R E R^o N abs setT W w Dw
  (fun _ _ => I) (@aer_ball_interior R n p r) reg.
have zero x (_ : W x) (out : ~ K x) : w x *: radial x = 0.
  by rewrite (aer_mean_outer profile (far _ out)).1 scale0r.
have test := @aer_weighted_stationarity R n m U V W ou var stationary
  (metric_open_ball_open p r) wu K w Dw radial Dg ck kw sw aer_mean_radial_field zero.
have total := real_total_integral_add var.1 test ib.
exists b; split=> //.
rewrite add0r in total; move: total.
congr (is_measure_integral _ (real_total_integrand _) _); apply: funext=> z.
rewrite /aer_bundle_cut; case: asboolP=> wz; last by rewrite add0r.
rewrite (aer_mean_radial_trace wz) (rule _ wz) dw (linZ (hom_linear (T z)))
  (bilZr (inner_bilinear hB)).
change (w (pos z)*(u (pos z) * m%:R+B (j (pos z)) (T z (g (pos z))))+
  2*(rate (pos z)*c)*(u (pos z) * proj z)+
  -w (pos z)*B (j (pos z)) (T z (g (pos z))) = u (pos z) *
    (m%:R*w (pos z) + 2*(rate (pos z)*c)*proj z)).
ring.
Qed.
(** Source for [aer_mean_radial_sign]: blueprint lt:monotonicity,
    eq:lt:mon:derivative. Replacing the radial projection by the
    full radius decreases the integral since df is nonpositive. *)
Theorem aer_mean_radial_sign (i d : R) :
  (forall x, W x -> 0 <= u x) ->
  int (cut (fun z => u (pos z)*w (pos z))) i ->
  int (cut (fun z => u (pos z)*(sq (pos z)*rate (pos z)))) d ->
  m%:R*i+2*c*d <= 0.
Proof.
move=> positive hi hd.
have [b [ib small]] := aer_mean_radial_identity.
have total := real_total_integral_add var.1
  (real_total_integral_scale var.1 m%:R hi)
  (real_total_integral_scale var.1 (2*c) hd).
apply: (le_trans _ small).
apply: (real_total_integral_le var.1 total ib)=> z.
rewrite /aer_bundle_cut; case: asboolP=> wz; last by rewrite !mulr0 add0r.
have radial : proj z <= sq (pos z).
  have h := (andP (aer_radial_defect_bounds (P z) (j (pos z)))).1.
  move: h; rewrite /aer_radial_defect aer_tilt_formE subr_ge0 (inner_symmetric hB (T z _))
    inner_norm_sqr; exact.
have neg : 2*(rate (pos z)*c) <= 0.
  apply: mulr_ge0_le0; first by rewrite ler0n.
  exact: (mulr_le0_ge0 (aer_mean_decrease profile _) (ltW c0)).
have cmp : m%:R*w (pos z)+2*(rate (pos z)*c)*sq (pos z) <=
    m%:R*w (pos z)+2*(rate (pos z)*c)*proj z.
  by rewrite lerD2l; exact: (ler_wnM2l neg radial).
apply: (le_trans _ (ler_wpM2l (positive _ wz) cmp)).
have eqn : m%:R*(u (pos z)*w (pos z))+
    2*c*(u (pos z)*(sq (pos z)*rate (pos z))) =
    u (pos z)*(m%:R*w (pos z)+2*(rate (pos z)*c)*sq (pos z)) by ring.
by rewrite eqn.
Qed.
End RadialMeanIdentity.
