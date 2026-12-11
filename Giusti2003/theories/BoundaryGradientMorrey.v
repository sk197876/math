(** Giusti (2003), section 10.3, Theorem 10.10, pp. 364–365.
    For the uncentred flat-boundary gradient estimate (10.51), apply
    the radius iteration of the printed proof of Theorem 10.11 to
    (10.42). The load moment includes the factor r² on the volume data. *)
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
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryGradientMorrey.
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
Variables outer beta : R.
Hypotheses (hBeta : 0 < beta) (hDim : beta < m%:R) (hOuter : 0 < outer).
Variable omega : R -> R.
Hypotheses (hOmega : forall s, 0 < s -> s < outer -> 0 <= omega s)
  (hFreeze : forall s, 0 < s -> s < outer -> forall x, Q s x ->
    (op (delta x) <= (omega s)%:E)%E)
  (hMod : forall eps, 0 < eps -> exists r, 0 < r /\
    forall s, 0 < s -> s < r -> omega s^+2 <= eps).

Theorem giusti_10_10_half_cube_gradient_morrey :
  exists r0 C0 : R, 0 < r0 /\ r0 < outer /\ 0 <= C0 /\
    forall (u g : X -> Y) (F f : X -> H) b0 B,
      Trace u F -> MH (Q outer) F b0 -> 0 <= B ->
      (forall s, 0 < s -> s < outer -> eqA s F f g) ->
      (forall s, 0 < s -> s < outer -> exists q z,
        MH (Q s) f q /\ MY (Q s) g z /\ q+s^+2*z <= B*real_power s beta) ->
      forall t, 0 < t -> t < r0 -> exists b,
        MH (Q t) F b /\ 0 <= b <= C0*(b0+B)*real_power t beta.
Proof.
have [C [hC hDecay]] := @giusti_10_42_half_cube_variable_gradient_decay R n k A A0 hB c M0 eta
  hc hRank hM0 hEta hEta1 hA0.
have [radius [K [hRad [hRadOut hIter]]]] :=
  @giusti_10_11_decay_from_frozen_comparison R omega C m%:R beta outer hC hBeta hDim hOuter hMod.
pose r0 := radius/2.
have hr0 : 0 < r0 by rewrite /r0 divr_gt0 // ltr0n.
have hrRad : r0 < radius by rewrite /r0; lra.
have hrOut := lt_le_trans hrRad hRadOut.
pose w := (real_power r0 beta)^-1.
have hw : 0 <= w by rewrite /w invr_ge0; exact: real_power_nonnegative.
pose C0 := Num.norm K*(w+C).
have hC0 := mulr_ge0 (normr_ge0 K) (addr_ge0 hw hC).
exists r0,C0; split; first exact hr0.
split; first exact hrOut.
split; first exact hC0.
move=> u g F f b0 B hTrace hF hB0 hEq hLoad.
pose cap (s : R) := Order.min s outer.
have hCap s : cap s <= outer by rewrite /cap ge_min lexx orbT.
have hCap0 s (hs : 0 < s) : 0 < cap s by rewrite /cap lt_min hs hOuter.
have hCapE s (hs : s <= outer) : cap s=s by rewrite /cap min_l.
have hData s : exists b, 0 < s -> MH (Q (cap s)) F b /\ b <= b0.
  case: (ltP 0 s)=> hs; last by exists 0.
  have hSub := @giusti_10_7_half_cube_nested R n (cap s) outer (hCap s).
  have [hMeas _] := @giusti_10_7_half_cube_volume R n (cap s) (hCap0 s hs).
  have [hF0 [b [hb hBD]]] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hLeb
    (Q outer) (Q (cap s)) hSub hMeas F b0 hF.1 hF.2.
  by exists b.
have [b hb] := choice hData.
have hPos s (hs : 0 < s) : 0 <= b s.
  have h := @total_integral_nonnegative R E (mu (Q (cap s))) _ _ (hm (Q (cap s)))
    (fun x => sqr_ge0 _) (hb s hs).1.2.
  by rewrite lee_fin in h.
have hMono s t : 0 < t -> t <= s -> b t <= b s.
  move=> ht hts.
  have hs := lt_le_trans ht hts.
  have hts0 : cap t <= cap s.
    rewrite {2}/cap le_min; apply/andP; split; last exact: hCap.
    have ht0 : cap t <= t by rewrite /cap ge_min lexx.
    exact: le_trans ht0 hts.
  have hSub := @giusti_10_7_half_cube_nested R n (cap t) (cap s) hts0.
  have [hMeas _] := @giusti_10_7_half_cube_volume R n (cap t) (hCap0 t ht).
  have [_ [d [hd hD]]] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hLeb
    (Q (cap s)) (Q (cap t)) hSub hMeas F (b s) (hb s hs).1.1 (hb s hs).1.2.
  by have eD := EFin_inj (measure_integral_unique (hb t ht).1.2 hd); rewrite eD.
have hStep s t : 0 < t -> t <= s -> s < outer ->
    b t <= C*(real_power (t/s) m%:R+omega s^+2)*b s+(C*B)*real_power s beta.
  move=> ht hts hso.
  have hs := lt_le_trans ht hts.
  have hF0 := (hb s hs).1.
  rewrite (hCapE s (ltW hso)) in hF0.
  have [q [z [hq [hz hB1]]]] := hLoad s hs hso.
  have hq0 : MH (Q s) (err f 0) q.
    have e0 : err f 0=f by apply: funext=> x; rewrite subr0.
    split; first by rewrite e0; exact: hq.1.
    by apply: (measure_integral_graph_equivalent _ hq.2)=> x v0; rewrite !real_total_integrand_graph subr0.
  have [v [hv hV]] := @hDecay s t (omega s) hs ht hts (@hOmega s hs hso) (@hFreeze s hs hso)
    u g F f 0 (b s) q z hTrace hF0 hq0 hz (@hEq s hs hso).
  have hv0 := (hb t ht).1.2.
  rewrite (hCapE t (ltW (le_lt_trans hts hso))) in hv0.
  have eV := EFin_inj (measure_integral_unique hv0 hv).
  rewrite eV.
  have hP := esym (@real_power_natural_exponent R (t/s) m (divr_ge0 (ltW ht) (ltW hs))).
  rewrite hP in hV.
  apply: le_trans hV _.
  have e0 : C*((real_power (t/s) m%:R+omega s^+2)*b s+B*real_power s beta) =
      C*(real_power (t/s) m%:R+omega s^+2)*b s+(C*B)*real_power s beta by ring.
  rewrite -e0 -addrA.
  exact: (@ler_wpM2l R C hC _ _ (lerD (lexx _) hB1)).
move=> t ht ht0.
have hT := (hb t ht).1.
rewrite (hCapE t (ltW (lt_trans ht0 hrOut))) in hT.
exists (b t); split; first exact hT.
apply/andP; split; first exact: hPos.
have h := hIter b (C*B) (mulr_ge0 hC hB0) hPos hMono hStep r0 t ht ht0 hrRad.
rewrite (@real_power_division R t r0 beta (ltW ht) hr0) in h.
pose d := real_power t beta.
have hd : 0 <= d := real_power_nonnegative t beta.
have e0 : K*(d*w*b r0+C*B*d) = K*(w*b r0+C*B)*d by ring.
rewrite -/d -/w e0 in h.
apply: le_trans h _.
have hb0 : 0 <= b0 := le_trans (hPos r0 hr0) (hb r0 hr0).2.
have hp : 0 <= w*b r0+C*B := addr_ge0 (mulr_ge0 hw (hPos r0 hr0)) (mulr_ge0 hC hB0).
have hBudget : w*b r0+C*B <= (w+C)*(b0+B).
  apply: le_trans (lerD (ler_wpM2l hw (hb r0 hr0).2) (lexx _)) _.
  rewrite mulrDl !mulrDr.
  have h1 := mulr_ge0 hw hB0.
  have h2 := mulr_ge0 hC hb0.
  lra.
apply: (@ler_wpM2r R d hd).
apply: le_trans (@ler_wpM2r R _ hp _ _ (ler_norm K)) _.
have hFinal := @ler_wpM2l R (Num.norm K) (normr_ge0 K) _ _ hBudget.
have eFinal : C0*(b0+B) = Num.norm K*((w+C)*(b0+B)) by rewrite /C0; ring.
by rewrite eFinal.
Qed.
End BoundaryGradientMorrey.
