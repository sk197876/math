(** OpenAI (2026), Lemma 2.7. A first bound for the
    distance of every support height from the configuration. *)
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

From Federer Require Import MeasureSplit MeasureFiniteUnionBound.
From OpenAI2026aer Require Import NormalList ListMatching ConfigurationFibre MissingArea.

From OpenAI2026aer Require Import PhysicalOrder ScalarSelection ScalarMass ConfigurationOutside.
From Federer Require Import EuclideanBallVolume MeasureScaleIntegral MeasureScaleBorelRegular.

From Federer Require Import CoveringFamilyUP MeasureSupport.
From OpenAI2026aer Require Import VerticalExtension ConfigurationMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ListLipschitz.
Variables (R : realType) (j q : nat).
Local Notation E := (R_n R j).
Local Notation hJ := (@euclidean_inner_productP R j).
Local Notation N := (inner_norm hJ).
Variable qp : (0 < q)%N.
Variable u : 'I_q -> E.
Local Notation dist := (aer_list_distance qp u).

(** Source for [aer_list_triangle]: blueprint lt:config,
    all support points. Use a nearest entry at y to bound
    the distance at x. *)
Lemma aer_list_triangle (x y : E) : dist x <= dist y+N (x-y).
Proof.
have [a [eq _]] := aer_list_nearest qp u y.
have [b [_ bd]] := aer_list_nearest qp u x.
have tri := inner_norm_triangle hJ (x-y) (y-u a).
rewrite addrA subrK in tri.
by rewrite eq [leRHS]addrC; exact (le_trans (bd a) tri).
Qed.
End ListLipschitz.

Section ConfigurationSupport.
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
Local Notation e := (aer_tube_tilt tube).
Local Notation l := (@aer_tube_weight R n m S U Xi D curved).
Local Notation M := ((2:R)^+m).
Local Notation coef := (M*(1+M*k^+2)).

Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation NT := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation GO := (@euclidean_operator_norm_is_norm R m n).
Local Notation Jac := (@euclidean_linear_jacobian R m n m).
Variables (W : set X) (A : set Y) (phi : E -> T) (psi : T -> E).
Hypothesis chart : is_norm_coordinate_system GN GT S W A phi psi 2%N.
Variables (C : E -> Hom E T) (M0 : T -> Hom T E).
Hypotheses (cm : norm_class GT GO A M0 1%N)
  (dc : forall y, W y -> has_norm_differential N NT W phi y (C y))
  (dm : forall x, A x -> has_norm_differential NT N A psi x (M0 x)).
Local Notation outer := [set x : Y | NT x < 4].
Variable Q : set Y.
Hypotheses (cq : compact Q) (qa : Q `<=` A) (oq : outer `<=` Q).
Local Notation B0 := (psi @` Q).
Local Notation Z := (psi @` outer).
Local Notation a := (fun x => Jac (M0 x)).
Local Notation rho := (measure_pushforward (phi : X -> Y) (measure_restrict nu B0)).
Local Notation mu := (measure_pushforward (phi : X -> Y) (measure_restrict Ha B0)).
Variables (j q : nat) (g : X -> R_n R j) (u : 'I_q -> R_n R j).
Variable qp : (0 < q)%N.
Local Notation dist x := (aer_list_distance qp u (g x)).
Local Notation ball := [set x : Y | NT x < 1].
Local Notation patch := (psi @` ball).
Local Notation cl := (@metric_closed_ball R Y 0 1).
Local Notation weight := (@local_varifold_weight R n m U V).
Local Notation omega := (euclidean_unit_ball_volume R m).
Variables (s A0 delta0 d B1 J0 w : R).
Local Notation c := ((s^+m)^-1).
Local Notation scaled := (measure_scale c mu).
Local Notation prj := (measure_scale c rho).
Local Notation err := (J0+A0*((8+4*q%:R)*B1)).
Hypotheses (sp : 0 < s) (ap : 0 < A0)
  (density : forall x, outer x -> A0^-1 <= c*a x <= A0)
  (dn : 0 <= d) (mass : (c%:E * (proj e Z + proj l Z) <= d%:E)%E).
Variables (mp : is_measure prj) (rp : is_radon_measure prj)
  (mr : is_measure scaled) (rr : is_radon_measure scaled).
Hypothesis sel : aer_ball_selection (fun x => c*a x) mp rp mr rr (fun x => count (psi x))
  A0 delta0 d B1 J0 w q.
Hypothesis stationary : @allard_local_total_first_variation R n m U V U = 0%E.
Local Notation NJ := (inner_norm (@euclidean_inner_productP R j)).
(** Source for [aer_configuration_support]: blueprint lt:config,
    all support points. Apply monotonicity on a ball of radius
    h*s about the proposed exceptional point. The lateral room
    is imposed only on the part of the doubled ball in U. *)
Theorem aer_configuration_support (x : X) (r delta h L0 : R) :
  0 <= delta -> aer_majority_configuration V p P g Ha patch u r delta ->
  0 < h -> 0 <= L0 -> measure_support weight x ->
  (forall y, metric_open_ball x (2*(h*s)) y -> U y -> patch (p y)) ->
  (forall y, metric_open_ball x (h*s) y -> U y -> NJ (g x-g y) <= L0 * mdist x y) ->
  q%:R*delta*(A0*omega)+(err+coef)*d < omega*h^+m ->
  dist x <= r+L0*(h*s).
Proof.
move=> dn' majority hp ln sx room lip small.
have ps := mulr_gt0 hp sp.
have [ck ks tk kz] := aer_configuration_compact chart qa oq.
have far y by' uy := tk _ (room y by' uy).
have low := aer_proper_ball_mass (aer_tube_open tube) integral stationary proper
  ck ks sx ps far.
apply/negP=> /negP; rewrite -ltNge=> large.
have doub : h*s < 2*(h*s) by rewrite ltr_pMl // ltr1n.
have outside y (by' : metric_open_ball x (h*s) y) (uy : U y) :
    patch (p y) /\ r < dist y.
  split; first exact (room y (lt_trans by' doub) uy).
  have le := le_trans (lip y by' uy) (ler_wpM2l ln (ltW by')).
  have hi := le_trans (aer_list_triangle qp u (g x) (g y)) (lerD (lexx _) le).
  by have := lt_le_trans large hi; rewrite ltrD2r.
have upper := aer_configuration_mass high mn tensor dh flat integral proper smooth
  chart cm dc dm cq qa oq sp ap density dn mass sel dn' majority
  (open_borel_set (metric_open_ball_open x (h*s))) outside.
have hi := le_trans low upper.
have scale : omega*(h*s)^+m = s^+m*(omega*h^+m) by rewrite exprMn; ring.
rewrite lee_fin scale in hi.
by move: small; rewrite ltNge -(ler_pM2l (exprn_gt0 m sp)) hi.
Qed.
End ConfigurationSupport.
