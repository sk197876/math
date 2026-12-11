(** Giusti (2003), section 10.3, Lemma 10.1 and equations (10.42)–(10.43).
    Estimate the frozen coefficient load by the modulus of continuity
    and apply the constant-coefficient half-cube estimates. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanRankOneOperatorPairing FiniteCoordinates EuclideanCoordinateTopology Hom
  HomCompositionDeterminant FiniteNormMetricPolish InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness RealMetricBackground SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms EllipticIntegrationByParts EllipticL2 EllipticL2Domination EllipticL2SquaredIntegral EllipticSymbolOperator Bilinear
  TotalScalarMeasurability RealTotalMeasurabilityProjection MeasurableGraphEquivalence PartialNormPower RealPowerNaturalHausdorff RealPower
  ExtendedPositivePower
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP MeasurableTotalBasic RealNormUP NormMetric
  PartialFunctionBasic SummableRealFunctionUP SummableRealArithmetic TotalScalarCutoff
  NormOpenDomainLaws NormDifferentialUP NormRegularity CurrentMapDifferential EllipticTestExtension
  VectorDaniellPairingMeasurability RadialHolderExtensionPolar BorelFunctionUP BorelFunctionBasic NormMetricScaleContinuity
  MeasureIntegralAlmostEquality LatticeL1ApproximationLaws.
From Giusti2003 Require Import BoundaryCoefficientMeasurability DirichletFieldMeasurability BoundaryEnergyPassage.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure
  BoundarySupportedCoefficientPair BoundarySmoothTestMoments BoundaryChartZeroTraceTest.
From Giusti2003 Require Import BoundaryGradientLoadGeneralComparison BoundaryDivergenceCoefficientFlux BoundaryDirichletZeroExtension
  BoundaryInhomogeneousGradientEstimates BoundaryTraceDifferenceMoment
  BoundaryFreezeDivergenceEquation BoundaryMatchingTraceSubtraction BoundaryNormalAffineTests.
From Giusti2003 Require Import DirichletGradientAssembly BoundaryMeasurableScalarProduct.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryVariableGradientEstimates.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation Form := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation G := (inner_norm_real_norm hH).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation E := (inner_metric_space hX).
Local Notation T := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation e := (@coordinate_basis R m).
Local Notation d := (@coordinate_basis R k).
Local Notation r1 := (@euclidean_rank_one_hom R m k).
Local Notation a := (@elliptic_form_value R H).
Local Notation op := (symmetric_operator_norm G.1 (fun z : R^o => Num.norm z)).

Local Notation hY := (@euclidean_inner_productP R k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation NY := (inner_norm hY).
Local Notation YT := (inner_metric_space hY).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f v := (is_measure_integral (mu W) (real_total_integrand f) v%:E).
Local Notation M W f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation sq f := (fun x => (N (f x))^+2).
Local Notation MH W f v := (M W f /\ I W (sq f) v).
Local Notation D f := (@current_map_differential R m k setT f).
Variables (A : X -> Form) (A0 : Form).
Hypothesis hB : forall p q, is_borel_function (fun x : E => (a (A x) p q : RT)).
Local Notation delta := (fun x => A0-A x).
Local Notation flux F := (fun x => @giusti_10_42_divergence_flux R m k (delta x) (F x)).
Local Notation load f g phi := (fun x => dot (f x) (D phi x)+dotY (g x) (phi x)).
Local Notation pair A F phi := (fun x => a (A x) (F x) (D phi x)).

Local Notation NX := (inner_norm hX).
Local Notation MY W f v := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> YT)) /\
  I W (fun x => (NY (f x))^+2) v).
Local Notation err F L := (fun x : X => F x-L).
Local Notation Trace u F := (@giusti_10_32_flat_trace R n k u F).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation mean t F avg := (forall i j, I (Q t) (fun x => F x (e i) j) (avg i j*(t*(2*t)^+n))).

Variables c M0 eta : R.
Hypotheses (hc : 0 < c) (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= a A0 (r1 v w) (r1 v w))
  (hM0 : 0 < M0) (hEta : 0 < eta) (hEta1 : eta < 1)
  (hA0 : (op A0 <= M0%:E)%E).

Local Lemma giusti_10_42_frozen_load_budget r omega (F f : X -> H) b f0 Q0 :
  0 <= omega -> (forall x, Q r x -> (op (delta x) <= omega%:E)%E) ->
  MH (Q r) F b -> MH (Q r) (err f Q0) f0 ->
  exists d0, MH (Q r) (err (fun x => f x+flux F x) Q0) d0 /\
    d0 <= 2*(f0+omega^+2*b).
Proof.
move=> hOm hOsc [hF hI] hF0.
have hB0 := @giusti_10_42_frozen_difference_borel R n k A A0 hB.
have [hW [w [hD /andP[_ hw]]]] := @giusti_10_42_divergence_flux_square_moment R m k (Q r)
  delta F hB0 omega b hOm hOsc hF hI.
have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m) d (@coordinate_basisP R k).
have hSep := @finite_norm_metric_separable R H N G _ _ hBasis.
have hNeg : M (Q r) (fun x => -flux F x).
  have hC := @measurable_total_constant R E (real_norm_metric_space (@scalar_absolute_value_norm R))
    (mu (Q r)) (hm (Q r)) (-1).
  have h := @giusti_10_1_measurable_scalar_product R E H dot hH (mu (Q r)) (hm (Q r)) hSep
    (fun _ => -1) (flux F) hC hW.
  have e0 : (fun x => (-1:R)*:flux F x) = fun x => -flux F x.
    by apply: funext=> x; rewrite scaleN1r.
  by rewrite e0 in h.
have hI0 : I (Q r) (sq (fun x => -flux F x)) w.
  by apply: (measure_integral_graph_equivalent _ hD)=> x z; rewrite !real_total_integrand_graph inner_normN.
have [d0 [h0 hD0]] := @giusti_10_25_field_difference_moment R E H dot hH (mu (Q r)) (hm (Q r))
  hSep (err f Q0) (fun x => -flux F x) f0 w hF0 (conj hNeg hI0).
have e0 : (fun x => (f x-Q0)-(-flux F x)) = err (fun x => f x+flux F x) Q0.
  by apply: funext=> x; rewrite opprK addrAC.
rewrite e0 in h0.
exists d0; split.
- split; first exact: h0.1.
  by apply: (measure_integral_graph_equivalent _ h0.2)=> x z; rewrite !real_total_integrand_graph opprK addrAC.
exact: le_trans (ler_norm _) (le_trans hD0 (ler_wpM2l (ler0n R 2) (lerD (lexx _) hw))).
Qed.

Local Notation eqA r F f g := (forall phi, is_elliptic_system_test (Q r) phi -> exists s : R,
  I half (pair A F phi) s /\ I half (load f g phi) s).

Local Lemma giusti_10_42_frozen_load_equation r omega (u g : X -> Y) (F f : X -> H) :
  0 < r -> 0 <= omega -> (forall x, Q r x -> (op (delta x) <= omega%:E)%E) ->
  Trace u F -> eqA r F f g ->
  forall phi, is_elliptic_system_test (Q r) phi -> exists s : R,
    I half (pair (fun _ => A0) F phi) s /\
    I half (fun x => dot (f x+flux F x-0) (D phi x)+dotY (g x) (phi x)) s.
Proof.
move=> hr hOm hOsc hTrace hEq phi hPhi.
destruct hTrace as (theta & p & q & a_j & b_j & _ & hQ & _).
have [z [hz hD]] := @giusti_10_42_frozen_divergence_equation R n k A A0 hB r omega F f g q
  hr hOm hOsc hQ hEq phi hPhi.
exists z; split; first exact hz.
by apply: (measure_integral_graph_equivalent _ hD)=> x t; rewrite !real_total_integrand_graph subr0.
Qed.

Theorem giusti_10_42_half_cube_variable_gradient_decay :
  exists C : R, 0 <= C /\ forall r t omega, 0 < r -> 0 < t -> t <= r -> 0 <= omega ->
  (forall x, Q r x -> (op (delta x) <= omega%:E)%E) ->
  forall (u g : X -> Y) (F f : X -> H) Q0 b f0 g0,
    Trace u F -> MH (Q r) F b -> MH (Q r) (err f Q0) f0 -> MY (Q r) g g0 -> eqA r F f g ->
    exists d0, I (Q t) (sq F) d0 /\
      d0 <= C*(((t/r)^+m+omega^+2)*b+f0+r^+2*g0).
Proof.
have [C [hC hDecay]] := @giusti_10_36_half_cube_inhomogeneous_gradient_decay R n k
  A0 c hc hRank eta M0 hM0 hEta hEta1 hA0.
exists (2*C); split; first exact: mulr_ge0 (ler0n R 2) hC.
move=> r t omega hr ht htr hOm hOsc u g F f Q0 b f0 g0 hTrace hF hf hg hEq.
have [d [hd hB0]] := @giusti_10_42_frozen_load_budget r omega F f b f0 Q0 hOm hOsc hF hf.
have hNew := @giusti_10_42_frozen_load_equation r omega u g F f hr hOm hOsc hTrace hEq.
have [v [hv hvB]] := @hDecay r t hr ht htr u g F (fun x => f x+flux F x) Q0 b d g0
  hTrace hF hd hg hNew.
exists v; split; first exact hv.
apply: le_trans hvB _.
have h := ler_wpM2l hC (lerD (lerD (lexx ((t/r)^+m*b)) hB0) (lexx (r^+2*g0))).
apply: le_trans h _.
have hB1 := @total_integral_nonnegative R E (mu (Q r)) _ _ (hm (Q r)) (fun x => sqr_ge0 (N (F x))) hF.2.
have hg1 := @total_integral_nonnegative R E (mu (Q r)) _ _ (hm (Q r)) (fun x => sqr_ge0 (NY (g x))) hg.2.
rewrite lee_fin in hB1 hg1.
rewrite -subr_ge0.
have e0 : 2*C*(((t/r)^+m+omega^+2)*b+f0+r^+2*g0) -
    C*((t/r)^+m*b+2*(f0+omega^+2*b)+r^+2*g0) = C*((t/r)^+m*b+r^+2*g0) by ring.
rewrite e0.
exact: mulr_ge0 hC (addr_ge0 (mulr_ge0 (exprn_ge0 _ (divr_ge0 (ltW ht) (ltW hr))) hB1) (mulr_ge0 (sqr_ge0 _) hg1)).
Qed.

Theorem giusti_10_43_half_cube_variable_gradient_oscillation :
  exists C : R, 0 <= C /\ forall r t omega, 0 < r -> 0 < t -> t <= r -> 0 <= omega ->
  (forall x, Q r x -> (op (delta x) <= omega%:E)%E) ->
  forall (u g : X -> Y) (F f : X -> H) Q0 (L : H) b D0 f0 g0,
    Trace u F -> MH (Q r) F b -> I (Q r) (sq (err F L)) D0 ->
    MH (Q r) (err f Q0) f0 -> MY (Q r) g g0 -> eqA r F f g ->
    exists avg d0, mean t F avg /\ I (Q t) (sq (err F (build avg))) d0 /\
      d0 <= C*((t/r)^+m.+2*D0+omega^+2*b+f0+r^+2*g0).
Proof.
have [C [hC hOsc0]] := @giusti_10_37_half_cube_inhomogeneous_gradient_general_comparison R n k
  A0 c hc hRank eta M0 hM0 hEta hEta1 hA0.
exists (2*C); split; first exact: mulr_ge0 (ler0n R 2) hC.
move=> r t omega hr ht htr hOm hOsc u g F f Q0 L b D0 f0 g0 hTrace hF hD hf hg hEq.
have [d [hd hB0]] := @giusti_10_42_frozen_load_budget r omega F f b f0 Q0 hOm hOsc hF hf.
have hNew := @giusti_10_42_frozen_load_equation r omega u g F f hr hOm hOsc hTrace hEq.
have [avg [v [hv [hV hvB]]]] := @hOsc0 r t hr ht htr u g F (fun x => f x+flux F x) Q0 L b D0 d g0
  hTrace hF hD hd hg hNew.
exists avg,v; split; first exact hv.
split; first exact hV.
apply: le_trans hvB _.
have h := ler_wpM2l hC (lerD (lerD (lexx ((t/r)^+m.+2*D0)) hB0) (lexx (r^+2*g0))).
apply: le_trans h _.
have hD1 := @total_integral_nonnegative R E (mu (Q r)) _ _ (hm (Q r))
  (fun x => sqr_ge0 (N (F x-L))) hD.
have hg1 := @total_integral_nonnegative R E (mu (Q r)) _ _ (hm (Q r)) (fun x => sqr_ge0 (NY (g x))) hg.2.
rewrite lee_fin in hD1 hg1.
rewrite -subr_ge0.
have e0 : 2*C*((t/r)^+m.+2*D0+omega^+2*b+f0+r^+2*g0) -
    C*((t/r)^+m.+2*D0+2*(f0+omega^+2*b)+r^+2*g0) = C*((t/r)^+m.+2*D0+r^+2*g0) by ring.
rewrite e0.
exact: mulr_ge0 hC (addr_ge0 (mulr_ge0 (exprn_ge0 _ (divr_ge0 (ltW ht) (ltW hr))) hD1) (mulr_ge0 (sqr_ge0 _) hg1)).
Qed.
End BoundaryVariableGradientEstimates.
