(** Giusti (2003), Theorems 10.10 and 10.12, used in Theorem 10.15.
    The quadratic gradient moment and its centred moment on a
    flat half-cube for a bounded pure divergence load. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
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
From Federer Require Import MeasureIntegralUniqueness RealPowerDivision RealPowerNaturalHausdorff.
From Giusti2003 Require Import BoundaryVariableGradientEstimates BoundaryCampanatoFrozenIteration BoundarySquareRestriction.
From Giusti2003 Require Import BoundaryCampanatoMeanMonotonicity BoundaryHessianCampanatoIteration BoundaryGradientMeanComparison.
From Giusti2003 Require Import BoundaryGradientMorrey.
From Giusti2003 Require Import BoundaryGradientCampanato.
From Federer Require Import MeasurableTotalBasic SummableRealFunctionUP RealPowerExponentOrder.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryPureDivergenceEndpoints.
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

Local Notation eqA r F f g := (forall phi, is_elliptic_system_test (Q r) phi -> exists s : R,
  I half (pair A F phi) s /\ I half (load f g phi) s).
Local Notation Cm F s b := (@giusti_10_13_half_cube_centred_moment R n k F s b).
Variables (outer L : R) (omega : R -> R).
Hypotheses (hOuter : 0 < outer) (hOuter1 : outer <= 1) (hL : 0 <= L)
  (hOmega : forall s, 0 < s -> s < outer -> 0 <= omega s <= L*real_power s 1)
  (hFreeze : forall s, 0 < s -> s < outer -> forall x, Q s x ->
    (op (delta x) <= (omega s)%:E)%E)
  (hMod : forall eps, 0 < eps -> exists r, 0 < r /\
    forall s, 0 < s -> s < r -> omega s^+2 <= eps).

Theorem giusti_10_57_flat_pure_divergence_endpoints :
  exists beta r0 K0 K1, 0 < beta /\ beta < m%:R /\ m%:R <= beta+2 /\
    0 < r0 /\ r0 < outer /\ 0 <= K0 /\ 0 <= K1 /\
    forall (u : X -> Y) (F f : X -> H) b0 B,
      Trace u F -> MH (Q outer) F b0 -> 0 <= B ->
      (forall s, 0 < s -> s < outer -> forall phi, is_elliptic_system_test (Q s) phi -> exists v,
        I half (pair A F phi) v /\ I half (fun x => dot (f x) (D phi x)) v) ->
      (forall s, 0 < s -> s < outer -> exists q, MH (Q s) f q /\ q <= B*real_power s m%:R) ->
      forall s, 0 < s -> s < r0 ->
        (exists r, MH (Q s) F r /\ r <= K0*(b0+B)*real_power s beta) /\
        (exists b, @giusti_10_13_half_cube_centred_moment R n k F s b /\
          b <= K1*(b0+B)*real_power s m%:R).
Proof.
pose beta : R := m%:R-1/2.
have hDim1 : (1:R) <= m%:R by rewrite ler1n.
have hBeta : 0 < beta by rewrite /beta; lra.
have hBetaM : beta < m%:R by rewrite /beta; lra.
have hBeta2 : m%:R <= beta+2 by rewrite /beta; lra.
have hOm0 s hs hS : 0 <= omega s := (andP (@hOmega s hs hS)).1.
have [rR [Cr [hrR [hrRO [hCr hRaw]]]]] :=
  @giusti_10_10_half_cube_gradient_morrey R n k A A0 hB c M0 eta
    hc hRank hM0 hEta hEta1 hA0 outer beta hBeta hBetaM hOuter omega hOm0 hFreeze hMod.
have hLam : (m%:R : R) < m%:R+2*1 by rewrite mulr1 ltrDl ltr0n.
have [bC [rC [Cc [hbC [hbCM [hbC2 [hrC [hrCO [hCc hCent]]]]]]]]] :=
  @giusti_10_12_half_cube_gradient_campanato R n k A A0 hB c M0 eta
    hc hRank hM0 hEta hEta1 hA0 outer 1 m%:R L omega hOuter (lexx _)
    (lt_le_trans ltr01 hDim1) hLam hL hOmega hFreeze hMod.
pose r0 := Order.min rR rC.
have hr0 : 0 < r0 by rewrite /r0 lt_min hrR hrC.
have hr0R : r0 <= rR by rewrite /r0 ge_min lexx.
have hr0C : r0 <= rC by rewrite /r0 ge_min lexx orbT.
have hr0O := le_lt_trans hr0R hrRO.
exists beta,r0,Cr,(2*Cc); split=> //; split=> //; split=> //; split=> //; split=> //.
split=> //; split; first exact: mulr_ge0 (ler0n R 2) hCc.
move=> u F f b0 B hT hB0 hBP hEq hLoad s hs hS.
pose g := (fun _ : X => (0:Y)).
have hG s0 : MY (Q s0) g 0.
  split; first exact: (@measurable_total_constant R E YT (mu (Q s0)) (hm (Q s0)) 0).
  have e0 : (fun x => (NY (g x))^+2)=(fun _ : E => (0:R)).
    by apply: funext=> x; rewrite /g inner_norm0 expr0n.
  by rewrite e0; exact: (@real_total_zero_integral R E (mu (Q s0)) (hm (Q s0))).
have hE s0 (hs0 : 0 < s0) (hS0 : s0 < outer) : eqA s0 F f g.
  move=> theta hTheta.
  have [v [hv hV]] := @hEq s0 hs0 hS0 theta hTheta.
  have e0 : load f g theta = (fun x => dot (f x) (D theta x)).
    by apply: funext=> x; rewrite /g (bil0l (inner_bilinear hY)) addr0.
  exists v; by rewrite e0.
have hV s0 (hs0 : 0 < s0) (hS0 : s0 < outer) t : 0 < t -> t <= m%:R -> exists q z,
    MH (Q s0) f q /\ MY (Q s0) g z /\ q+s0^+2*z <= B*real_power s0 t.
  move=> ht hTM.
  have [q [hq hQ]] := @hLoad s0 hs0 hS0.
  exists q,0; split=> //; split; first exact: hG.
  rewrite mulr0 addr0.
  apply: le_trans hQ (@ler_wpM2l R B hBP _ _ _).
  exact: (@real_power_exponent_order_below_one R s0 t m%:R (ltW hs0) (le_trans (ltW hS0) hOuter1) ht hTM).
have hR s0 hs0 hS0 := @hV s0 hs0 hS0 beta hBeta (ltW hBetaM).
have hC s0 hs0 hS0 := @hV s0 hs0 hS0 bC hbC (ltW hbCM).
have hS' s0 (hs0 : 0 < s0) (hS0 : s0 < outer) : exists Q0 q z,
    MH (Q s0) (err f Q0) q /\ MY (Q s0) g z /\ q+s0^+2*z <= B*real_power s0 m%:R.
  have [q [z [hq [hz hQ]]]] := @hV s0 hs0 hS0 m%:R (lt_le_trans ltr01 hDim1) (lexx _).
  exists 0,q,z; split; last exact: (conj hz hQ).
  split.
  - have e0 : err f 0=f by apply: funext=> x; rewrite subr0.
    by rewrite e0; exact: hq.1.
  have e0 : sq (err f 0)=sq f by apply: funext=> x; rewrite subr0.
  by rewrite e0; exact: hq.2.
split.
- have [q [hq /andP[_ hQ]]] := @hRaw u g F f b0 B hT hB0 hBP hE hR s hs (lt_le_trans hS hr0R).
  by exists q.
have [q [hq /andP[_ hQ]]] := @hCent u g F f b0 B B hT hB0 hBP hBP hE hC hS' s hs (lt_le_trans hS hr0C).
exists q; split=> //.
have hb00 : 0 <= b0.
  have h := @total_integral_nonnegative R E (mu (Q outer)) _ _ (hm (Q outer)) (fun x => sqr_ge0 _) hB0.2.
  by rewrite lee_fin in h.
have hE0 : b0+B+B <= 2*(b0+B).
  have e0 : 2*(b0+B)=(b0+B+B)+b0 by ring.
  by rewrite e0 lerDl.
apply: le_trans hQ _.
have e0 : 2*Cc*(b0+B)*real_power s m%:R=Cc*(2*(b0+B))*real_power s m%:R by ring.
rewrite e0.
exact: (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _ (@ler_wpM2l R Cc hCc _ _ hE0)).
Qed.
End BoundaryPureDivergenceEndpoints.
