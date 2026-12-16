(** OpenAI (2026), Lemma 2.7. Restrict the area formula
    to points missed by the lists of the good fibres. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP FiniteCoordinates
  MetricSubsetBackground RealMetricBackground EuclideanSubmanifoldUP
  HomInner InnerNormedTopology NormRegularity.
From Allard Require Import AllardHomInnerProduct AllardGrassmann AllardVarifolds
  AllardImageVarifoldMaps AllardFiniteSecondFundamentalForm.
From MK2 Require Import HeightProjectorPairings.
From Federer1959 Require Import NearestPointContinuity.
From OpenAI2026aer Require Import TangentTensor MeanField RelativeDerivative TubeTilt
  NearestTube TubeJacobian TubeArea ProjectionMass CountIntegral.

From Federer Require Import MeasureUP MeasureIntegralUP MeasurePushforward
  MeasureDensity CharacteristicFunctionUP CharacteristicFunctionSealed
  HausdorffMeasure BorelFunctionUP TopologicalBorel ExtendedRealOrderTopology
  SummableRealFunctionUP PartialFunctionBasic.
From Allard Require Import AllardLocalVarifolds AllardCompactnessStatement.
From OpenAI2026aer Require Import LocalArea FibreCount ImageComparison.
From OpenAI2026aer Require Import ReferenceWeight TubeComparison.
From Federer Require Import MeasureIntegralAlmostEquality RealSubsetIntegralGraph MeasureSubsetIntegral
  PartialZeroExtension MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic
  MeasureBasic CompactMaximum SubmanifoldBorel StieltjesDaniellIntegral
  PartialFunctionUP MeasureRestriction BorelFamilyBasic BorelFunctionBasic.
From OpenAI2026aer Require Import DensityCount CountAgreement TubeDensityArea.

From Federer Require Import PushforwardMeasurableSets.
From OpenAI2026aer Require Import WeightedImage DensityComparison.
From OpenAI2026aer Require Import ScalarError.
From Federer Require Import RealNormUP NormMetric EuclideanHomOperator
  EuclideanLinearJacobian NormCoordinateSystemUP InnerNormInequalities
  BorelRegularMeasureUP RadonMeasureUP EuclideanDistributionMeasureContext.
From OpenAI2026aer Require Import CoordinateGradient CoordinateTest CompactCoordinates
  ReferenceArea ChartPullback ChartCount ScalarArea ScalarTests ProjectedRadon ProjectedComparison.
From OpenAI2026aer Require Import ProjectedArea FibreEntries DensityEntries WeightedFormula.

From Federer Require Import EuclideanLebesgueDimensions BorelFiniteRealProduct
  SummableRealFunctionUP.
From OpenAI2026aer Require Import WeightedChart ScalarReciprocal ScaledPatch.

From Federer Require Import MetricClosedBalls EuclideanClosedBallCompact MeasureIntegralUniqueness.
From Allard Require Import AllardLocalFirstVariation.
From OpenAI2026aer Require Import LiftCurvature RealIntegrals CountGradient BundleCut
  PotentialProfile ScalarFrame ScalarField ScalarTrace ScalarCurvature ScalarMetric
  ScalarFactors WeightedDivision MultiplierBounds MultiplierLength MultiplierVariation
  GradientRow GradientData CountAction CountPotential CountUniform PotentialWeakSum
  MultiplierScale MultiplierGradient.

From Federer Require Import NonnegativeSum NonnegativeSumSupport NonnegativeSumCountable
  MeasureCharacteristicIntegral MeasureAlmostBasic BorelFamilyBasic.
From OpenAI2026aer Require Import ScalarEnergy.

From Federer Require Import CharacteristicBorel RadonBorelRegularity
  SummableRealArithmetic LatticeL1ApproximationLaws HausdorffClosedCoverAgreement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MissingArea.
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
Variable S : set X.
Variable U : set X.
Variable k : R.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Local Notation pos := (fun z : L => pt (inc z)).
Local Notation p := (@federer1959_nearest_point R n (closure S)).
Local Notation F := (fun z : L => p (pos z)).
Hypothesis tube : @aer_nearest_tube R n m S U k.

Hypotheses (high : @is_euclidean_submanifold R n m 3 S)
  (mn : (m <= n)%N).

Variable Xi : E -> J.
Variable D : E -> H.
Variable curved : bool.
Hypotheses (tensor : @aer_reference_tensor R n m S Xi)
  (dh : @aer_tangential_derivative R n m S (aer_mean_field Xi) D)
  (flat : curved = false -> forall y, S y -> forall u v, Xi y u v = 0).
Variable V : set L -> \bar R.
Hypotheses (integral : is_local_integral_varifold V)
  (proper : @aer_proper_on_support R n m U V p S).
Variable P : E -> H.
Hypothesis smooth : is_norm_class_one_field N N U p P.
Local Notation count := (@aer_density_count R n m U V p P).
Local Notation Ha := (@hausdorff_measure R X m).
Local Notation int mu f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation nu := (measure_pushforward p (@local_varifold_weight R n m U V)).
Local Notation proj w := (measure_pushforward F (measure_with_density V (real_total_integrand w))).
Local Notation Jp z := (@image_bundle_jacobian R n m P (inc z)).
Local Notation points := (@aer_counted_points R n m U V P).
Local Notation chi := (@CharacteristicFunction.value R X).
Local Notation laws := (@CharacteristicFunction.laws R X).
Local Notation chiL := (@CharacteristicFunction.value R L).
Local Notation lawsL := (@CharacteristicFunction.laws R L).
Variables (K D0 O : set X).
Hypotheses (ck : compact K) (ks : K `<=` S) (dk : D0 `<=` K)
  (bd : borel_set D0) (bo : borel_set O)
  (miss : forall x, O x -> D0 (p x) -> ~ points x).
Local Notation cut := ((F @^-1` D0) `&` (pos @^-1` O)).
Local Notation weighted := (@aer_density_weighted_count R n m U V p P (chi O)).

(** Source for [aer_missing_count]: blueprint lt:config,
    all support points. The weight vanishes at every
    counted point over the prescribed part of the base. *)
Lemma aer_missing_count :
  forall y, chi D0 y * fine (weighted y) = 0.
Proof.
move=> y; case: (pselect (D0 y))=> dy; last by rewrite (characteristic_off_set (laws _) dy) mul0r.
have zero : weighted y = 0%E.
  apply: nonnegative_sum_zero=> x [px tx].
  have no : ~ O x by move=> ox; apply: (@miss x ox _ tx); rewrite px.
  by rewrite (characteristic_off_set (laws _) no) mul0e.
by rewrite zero fine0 mulr0.
Qed.

(** Source for [aer_missing_area]: blueprint lt:config,
    all support points. The integral of the projection
    Jacobian over the restricted set is zero. *)
Lemma aer_missing_area :
  int V (fun z => chiL cut z * Jp z) 0.
Proof.
have bu := (@borel_iff_characteristic_borel R X O).1 bo.
have bg := (@borel_iff_characteristic_borel R X D0).1 bd.
have rng (A : set X) x : 0 <= chi A x <= 1.
  case: (pselect (A x))=> ax.
  - by rewrite (characteristic_on_set (laws _) ax) ler01 lexx.
  by rewrite (characteristic_off_set (laws _) ax) ler01 lexx.
have off y (no : ~ K y) : chi D0 y = 0.
  exact (characteristic_off_set (laws D0) (fun dy => no (@dk y dy))).
have bk := closed_borel_set (compact_closed (@metric_hausdorff R X) ck).
have finite := @aer_projected_mass_finite R n m U V integral.1 p S K K proper
  ck ks (@subset_refl X K).
have [var [c [A0 [posc inside measurable rect expansion]]]] := integral.
have sheets : aer_sheets V A0 c by constructor.
have m0 : 0 < (2:R)^+m by rewrite exprn_gt0.
have jb z := (andP (@aer_nearest_weight_bound R n m U S k mn tube P smooth z)).2.
have maps := @aer_tube_range R n m S U k tube.
have [b [vi hi]] := aer_weighted_positive var (aer_tube_open tube) smooth
  mn sheets bu (rng O) m0 jb maps proper bk finite ler01 bg (rng D0) off.
have same : (fun y => chi D0 y * fine (weighted y)) = (fun _ => 0) :=
  funext aer_missing_count.
rewrite same in hi.
have zero := measure_integral_unique hi (real_total_zero_integral (@hausdorff_measure_is_measure R X m)).
rewrite zero in vi.
have eqn : (fun z => chi D0 (F z) * (chi O (pos z)*Jp z)) =
    (fun z => chiL cut z * Jp z).
  apply: funext=> z; case: (pselect (D0 (F z)))=> dz.
  - rewrite (characteristic_on_set (laws _) dz) mul1r.
    case: (pselect (O (pos z)))=> oz.
    + have ez : cut z := conj dz oz.
      by rewrite (characteristic_on_set (laws _) oz) (characteristic_on_set (lawsL _) ez).
    have ne : ~ cut z by move=> [_ oz']; exact (oz oz').
    by rewrite (characteristic_off_set (laws _) oz) (characteristic_off_set (lawsL _) ne).
  have ne : ~ cut z by move=> [dz' _]; exact (dz dz').
  by rewrite (characteristic_off_set (laws _) dz) (characteristic_off_set (lawsL _) ne) !mul0r.
by rewrite -eqn.
Qed.
Local Notation e := (aer_tube_tilt tube).
Local Notation l := (@aer_tube_weight R n m S U Xi D curved).
Local Notation M := ((2:R)^+m).
Local Notation coef := (M*(1+M*k^+2)).

(** Source for [aer_missing_mass]: blueprint lt:config,
    all support points. The mass not seen by the area
    formula is bounded by the integrated Jacobian error
    on a compact part of the outer ball. *)
Theorem aer_missing_mass (Z : set X) (b : R) :
  K `<=` Z -> (proj e Z + proj l Z <= b%:E)%E ->
  (V cut <= (coef*b)%:E)%E.
Proof.
move=> kz mass.
have var := integral.1.
have cf : continuous F := aer_projected_continuous smooth.
have bc := borel_family_binary_intersection (borel_sets_family L)
  (borel_function_preimage (continuous_borel_function cf) bd)
  (borel_function_preimage (continuous_borel_function (@aer_position_continuous R n m U)) bo).
have mc := borel_regular_borel_measurable var.1 (radon_borel_regular var.1 var.2) bc.
have sub : cut `<=` F @^-1` K by move=> z [dz _]; exact (@dk _ dz).
have finite := @aer_projected_mass_finite R n m U V var p S K K proper
  ck ks (@subset_refl X K).
have fc : V cut \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative var.1 _)).
  exact (le_lt_trans (measure_mono var.1 sub) finite).
have h := aer_characteristic_integral var.1 mc.
rewrite -(fineK fc) in h.
have diff := real_total_integral_subtract var.1 h aer_missing_area.
have [v [vi hi]] := aer_scalar_patch_energy tensor var proper ck ks high dh smooth kz mass.
have cn : 0 <= coef by apply: mulr_ge0; [exact: exprn_ge0|apply: addr_ge0];
  [exact: ler01|apply: mulr_ge0; [exact: exprn_ge0|exact: sqr_ge0]].
rewrite -(fineK fc) lee_fin.
apply: (le_trans _ (ler_wpM2l cn hi)).
rewrite -[fine _]subr0; apply: (le_trans (ler_norm _)).
apply: (aer_real_integral_bound var.1 diff vi)=> z.
case: (pselect (cut z))=> ez.
- rewrite (characteristic_on_set (lawsL _) ez) (characteristic_on_set (laws _) (sub z ez))
    !mul1r distrC.
  exact (aer_tube_weight_error tube D tensor flat mn smooth z).
rewrite (characteristic_off_set (lawsL _) ez) mul0r subr0 normr0.
apply: mulr_ge0=> //; apply: mulr_ge0.
- case: (pselect (K (F z)))=> kz'.
  + by rewrite (characteristic_on_set (laws _) kz') ler01.
  by rewrite (characteristic_off_set (laws _) kz').
apply: addr_ge0; first exact (aer_tube_tilt_nonnegative tube z).
exact (@aer_tube_weight_nonnegative R n m S U Xi D curved z).
Qed.
End MissingArea.
