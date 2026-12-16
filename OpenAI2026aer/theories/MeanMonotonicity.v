(** OpenAI (2026), Lemma 2.1(3), blueprint lt:monotonicity.
    The mean of a nonnegative weakly subharmonic function
    with a decreasing radial cutoff. *)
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
From Federer Require Import DifferentialGradientUP.

From Federer Require Import NormClassOneActualField NormClassOneRestriction.
From OpenAI2026aer Require Import RadialProjection WeakSubharmonic RadialMeanTest RadialMeanIdentity.
From Allard Require Import AllardRadialSmoothLocalisation.
From OpenAI2026aer Require Import CutoffRemainder ScaledMean MeanLocalisation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section MeanMonotonicity.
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
  (u0 : forall x, W x -> 0 <= u x)
  (var : allard_local_varifold V) (wu : W `<=` U) (r0 : 0 < r).
Local Notation t := (fun z : L => sq (pos z)).

Hypotheses (grad : forall x, W x -> is_differential_gradient B (Du x) (g x))
  (ou : open U) (stationary : var0) (weak : @aer_weak_subharmonic R n m U V W g).
Variables (a beta : R) (f df : R -> R).
Hypotheses (profile : aer_mean_cutoff a (beta^+2) f df) (bh : 0 < beta < 1).
Local Notation moment c := (cut (fun z => u (pos z)*f (c*t z))).

(** Source for [aer_mean_moments]: blueprint lt:monotonicity,
    eq:lt:mon:derivative and eq:lt:mon:identity. *)
Theorem aer_mean_moments :
  exists F : R -> R, forall c : R, 0 < c -> 1 <= c*r^+2 ->
    int (moment c) (F c) /\ exists v, D F c v /\ m%:R*F c+2*c*v <= 0.
Proof.
have r2 := exprn_gt0 2 r0.
have one : 1 <= (r^+2)^-1*r^+2 by rewrite mulVf ?lt0r_neq0.
have ri : 0 < (r^+2)^-1 by rewrite invr_gt0.
have [cc cw _] := @aer_mean_test_support R n p r r0 _ ri beta bh one.
have [w [w0 wt summ agree]] := @aer_mean_localisation R n m U V p r u Du du u0
  var wu r0 _ cc cw.
have [A mass] : summable_real_functions V w.
  have eqn : w = (fun z => w z*1) by apply: funext=> z; rewrite mulr1.
  rewrite eqn; exact: (summ (fun _ => 1) (fun _ => cvg_cst _)).
have sf := aer_mean_profile profile.
have cf := @allard_radial_scalar_class_zero_continuous R f
  ((@norm_class_zeroP R R^o R^o abs abs GA GA setT f).1 (sf.1 0%N)).
have cd := @allard_radial_scalar_derivative_regular R f df sf.1 sf.2.
have sc (b : R) : continuous (fun y : line => (b*y : line)).
  by move=> y; apply: cvgM; [exact: cvg_cst | exact: cvg_id].
have ex (b : R) : exists i : R, int (fun z => w z*f (b*t z)) i.
  exact: (summ (fun y => f (b*y)) (fun y => continuous_comp (sc b y) (cf _))).
have [F hi] := choice ex.
exists F=> c c0 cr.
have [v hv] : summable_real_functions V (fun z => w z*(t z*df (c*t z))).
  apply: (summ (fun y => y*df (c*y)))=> y.
  apply: cvgM; first exact: cvg_id.
  exact: (continuous_comp (sc c y) (cd _)).
have deriv := @aer_cutoff_derivative R f df sf L V var.1 w t F _ _ _ _
  r2 (ltW c0) w0 wt mass hi hv.
have [_ _ far] := @aer_mean_test_support R n p r r0 c c0 beta bh cr.
have mi := hi c.
rewrite (agree (fun y => f (c*y)) (fun x hx => (aer_mean_outer profile (far _ hx)).1)) in mi.
have outside x (hx : ~ metric_closed_ball p (beta*r) x) :
    sq x*df (c*sq x) = 0 by rewrite (aer_mean_outer profile (far _ hx)).2 mulr0.
rewrite (agree (fun y => y*df (c*y)) outside) in hv.
split=> //; exists v; split=> //.
exact: (@aer_mean_radial_sign R n m U V p r u Du g du grad ou var stationary wu
  r0 weak a beta f df c profile bh c0 cr _ _ u0 mi hv).
Qed.
(** Source for [aer_mean_monotonicity]: blueprint lt:monotonicity,
    eq:lt:mon:upper. The comparison uses the unnormalised integrals. *)
Theorem aer_mean_monotonicity :
  (0 < m)%N -> exists F : R -> R, forall s : R, 0 < s <= r ->
    int (moment ((s^-1)^+2)) (F s) /\ F s*r^+m <= F r*s^+m.
Proof.
move=> m0; have [G prop] := aer_mean_moments.
exists (fun s => G ((s^-1)^+2))=> s /andP[s0 sr].
have rs : r^-1 <= s^-1 by rewrite lef_pV2.
have one : 1 <= (s^-1)^+2*r^+2.
  rewrite -exprMn; apply: exprn_ege1.
  by rewrite mulrC ler_pdivlMr // mul1r.
split.
- exact: (prop _ (exprn_gt0 2 (ltac:(by rewrite invr_gt0) : 0 < s^-1)) one).1.
have rate c (c0 : 0 < c) (cr : 1 <= c*r^+2) := (prop c c0 cr).2.
have cmp := @aer_scaled_mean_nonincreasing R m G r m0 r0 rate r^-1 s^-1
  (andb_true_intro (conj (lexx _) rs)).
move: cmp; by rewrite !exprVn [leLHS]mulrC [leRHS]mulrC ler_pdivrMr ?exprn_gt0 //
  mulrAC ler_pdivlMr ?exprn_gt0.
Qed.
End MeanMonotonicity.
