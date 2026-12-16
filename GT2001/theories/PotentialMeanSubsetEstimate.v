(** Gilbarg and Trudinger (2001), Lemma 7.16, pp. 162–163,
    (7.41). Average the segment identity over a subset of a convex domain,
    as used in Menne (2012), Lemma 6.1.
    The homothety along each segment and the opposite order of
    integration bound the mean difference by the order-one potential. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology num_normedtype ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormLinearDomainLaws NormOpenDomainLaws NormClassOneUP NormClassOneRestriction
  Hom InnerConvex FiniteNormEquivalence NormDifferentialUP NormBoundedLinearTopology
  EuclideanLebesgueDimensions EuclideanLebesgueHaar EuclideanLebesgueBoxes
  LebesgueScalarMeasure RealMetricBackground BorelRegularMeasureUP BorelRegularRestriction
  BorelFunctionUP BorelFunctionBasic TopologicalBorel TopologicalProductMaps
  MeasureUP MeasureBasic MeasurableFunctionUP MeasureRestriction MeasureIntegralUP MeasureIntegralAbsolute
  MeasureIntegralComparison MeasureIntegralGraphEquivalence MeasureAlmostUP MeasureAlmostBasic
  MeasureSubsetIntegral MeasureNonnegativeIntegral RestrictedTotalLone RestrictedIntegralIdentity
  AdmissibleDeformationRectifiableRestriction EuclideanCartesianAlmost ProductMeasure CountablyMeasurableUP CountablyMeasurableFunctions
  CountablyMeasurableNullModification ExtendedRealOrderTopology PartialFunctionUP
  PartialExtendedOrderLoci PartialAbsolutePartsGraph PartialProductSections
  SummableRealFunctionUP SummableRealArithmetic RealPower TotalScalarCutoff.
From GT2001 Require Import PotentialRadialMeasurability.
From GT2001 Require Import PotentialFubiniBounds PotentialMeanTimeEnvelope
  PotentialMeanSegmentBorel PotentialMeanEnvelopeBorel PotentialMeanProductData
  PotentialMeanSubsetFubini PotentialMeanFubiniBounds PotentialMeanSubsetProduct
  PotentialMeanSubsetSpatialEnvelope.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MeanSubsetEstimate.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation M := (real_line_metric R).
Local Notation MT := [the topologicalType of (M*T)%type].
Local Notation NS := (fun z : R^o => `|z|).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation hL1 := (@lebesgue_scalar_is_measure R).
Local Notation I := [set t : R | t \in `[0,1]].
Local Notation time := (measure_restrict L1 I).
Local Notation ht := (measure_restrict_is_measure hL1 I).
Variables (U A : set T) (x : T) (dmax : R).
Local Notation space := (measure_restrict Leb U).
Local Notation hs := (measure_restrict_is_measure hLeb U).
Local Notation pair := (product_measure ht hs).
Local Notation hm := (product_measure_is_measure ht hs).
Local Notation avg := (measure_restrict Leb A).
Local Notation hAvg := (measure_restrict_is_measure hLeb A).
Local Notation signed := (product_measure ht hAvg).
Local Notation hSigned := (product_measure_is_measure ht hAvg).
Local Notation F t y := (x+t*:(y-x)).
Variables (u : T -> R^o) (D : T -> Hom T R^o) (f : T -> M).
Local Notation J p := (D (F p.1 p.2) (p.2-x)).
Local Notation P p := (f (F p.1 p.2)*NX (p.2-x)).
Local Notation H p := (gt_7_16_mean_time_envelope n (NX (p.2-x)) dmax (f p.2) p.1).
Local Notation realI mu g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Local Lemma gt_7_16_mean_section_borel (g : M*T -> M) t :
  is_borel_function g -> is_borel_function (fun y : T => g (t,y)).
Proof.
move=> hg.
apply: (@borel_function_composition T MT M (fun y : T => (t,y)) g _ hg).
apply: continuous_borel_function; apply: topological_pair_continuous; first exact: cst_continuous.
by move=> y; exact: cvg_id.
Qed.

Local Lemma gt_7_16_mean_absolute_comparison (g k : T -> R) a b :
  realI avg g a -> realI avg k b ->
  measure_almost_everywhere avg [set y | `|g y| <= k y] ->
  `|a| <= b.
Proof.
move=> ha hb hDom.
have [v [hv hLe]] := @measure_integral_absolute_bound R T avg hAvg _ _ ha.
have hV : (v <= b%:E)%E.
  apply: (@measure_integral_monotone R T avg hAvg _ _ _ _ hv hb).
  apply: (@measure_almost_everywhere_mono R T avg hAvg _ _ _ hDom)=> y hy.
  exists (`|g y|)%:E,(k y)%:E; split.
  - exists (g y)%:E; split; first by rewrite real_total_integrand_graph.
    exact: abse_EFin.
  by split; [rewrite real_total_integrand_graph | rewrite lee_fin].
by move: (le_trans hLe hV); rewrite abse_EFin lee_fin.
Qed.

Theorem gt_7_16_subset_mean_potential (v vu a b B : R) :
  (0 < n)%N -> 0 < dmax -> 0 < v -> open U -> is_inner_convex U -> U x ->
  borel_set A -> A `<=` U -> (forall y, U y -> NX (y-x) <= dmax) ->
  is_norm_class_one_field NX NS setT u D ->
  is_borel_function f -> (forall y, 0 <= f y) ->
  (forall y, U y -> f y <= B) ->
  (forall y z, U y -> `|D y z| <= f y*NX z) ->
  avg setT = v%:E -> space setT = vu%:E -> realI avg u a ->
  is_measure_subset_integral Leb U (real_total_integrand (fun y : T =>
    f y*real_power (NX (y-x)) (1-n%:R))) b%:E ->
  `|u x-a/v| <= (dmax^+n/(n%:R*v))*b.
Proof.
move=> hn hs0 hv open_U convex hx hAborel A_U hDist hD hFB hf hB hDer hMass hVolume hA hPot.
have hU := open_borel_set open_U.
have hUM := euclidean_borel_measurable hU.
have hIM := lebesgue_scalar_borel_measurable (@gt_7_16_mean_time_borel R).
have hS := @borel_regular_restrict_borel R T Leb hLeb (@euclidean_lebesgue_borel_regular R n) U hU.
have hReg := @gt_7_16_mean_product_regular R n U hU.
have hAvg_reg := @borel_regular_restrict_borel R T Leb hLeb (@euclidean_lebesgue_borel_regular R n) A hAborel.
have hSigned_reg := @gt_7_16_mean_product_regular R n A hAborel.
have [m hmE] := @gt_7_16_mean_product_mass R n A v hMass.
have hCount := @gt_7_16_mean_product_countable R n U vu hVolume.
have hCountSigned := @gt_7_16_mean_product_countable R n A v hMass.
have count_signed g : is_measure_measurable_function signed (real_total_integrand g) ->
    is_countably_measure_measurable_function signed (0 : extended_real_line R) (real_total_integrand g).
  move=> hg.
  exact (@countably_measurable_function_on_countable_source R [the choiceType of (R*T)%type]
    (extended_real_line R) signed hSigned 0 (real_total_integrand g)
    (@extended_real_zero_closed R) hCountSigned hg).
have hCountF g : is_measure_measurable_function pair (real_total_integrand g) ->
    is_countably_measure_measurable_function pair (0 : extended_real_line R) (real_total_integrand g).
  move=> hg.
  exact (@countably_measurable_function_on_countable_source R [the choiceType of (R*T)%type]
    (extended_real_line R) pair hm 0 (real_total_integrand g)
    (@extended_real_zero_closed R) hCount hg).
have hB0 : 0 <= B := le_trans (hf x) (hB x hx).
have hE t y : 0 < t -> t <= 1 -> U y -> U (F t y).
  move=> ht0 ht1 hy.
  have from_convex := @convex x y hx hy t (ltW ht0) ht1.
  have same : F t y = (1-t)*:x+t*:y by rewrite scalerBr addrA addrAC scalerBl scale1r.
  by rewrite same.
have hMaj t y : 0 < t -> t <= 1 -> U y -> `|P (t,y)| <= B*dmax.
  move=> ht0 ht1 hy; rewrite /= (ger0_norm (mulr_ge0 (hf _) (inner_norm_nonnegative hX _))).
  exact: ler_pM (hf _) (inner_norm_nonnegative hX _) (hB _ (hE t y ht0 ht1 hy)) (hDist y hy).
have hVal t y : 0 < t -> t <= 1 -> U y -> `|J (t,y)| <= P (t,y).
  by move=> ht0 ht1 hy; apply: hDer; exact: hE t y ht0 ht1 hy.
have hTB := @gt_7_16_mean_time_positive_almost R.
have hSB := @measure_restrict_almost_everywhere_set R T Leb hLeb U.
have hSA := @measure_restrict_almost_everywhere_set R T Leb hLeb A.
have hPS := @product_measure_almost_everywhere_factors R R T time avg ht hAvg _ _ hTB hSA.
have hJB := @gt_7_16_mean_segment_borel R n x u D hD.
have hPB := @gt_7_16_mean_segment_majorant_borel R n x f hFB.
have hHB := @gt_7_16_mean_time_envelope_borel R n x dmax f hFB.
have hJM := @gt_7_14_borel_integrand R MT signed hSigned hSigned_reg (fun p => J p) hJB.
have hHM := @gt_7_14_borel_integrand R MT pair hm hReg (fun p => H p) hHB.
have hJoint : measure_almost_everywhere signed [set p | `|J p| <= B*dmax].
  apply: (@measure_almost_everywhere_mono R _ signed hSigned _ _ _ hPS)=> -[t y] [/andP [ht0 ht1] Ay].
  have hy := @A_U y Ay.
  apply: le_trans (hVal t y ht0 ht1 hy) _.
  exact: le_trans (ler_norm _) (hMaj t y ht0 ht1 hy).
have [j hj] := @gt_finite_real_integral_of_bound R _ signed hSigned _ m _ hmE hJM hJoint.
have interior_U y : U y -> norm_domain_interior NX U y.
  move=> hy; apply: (norm_domain_interior_neighbourhood GX U y).2.
  apply: (inner_real_norm_same_nbhs hX y U).1.
  exact: open_nbhs_nbhs (conj open_U hy).
have hDU := @norm_class_one_field_open_restriction R _ R^o NX NS setT U u D
  (fun _ _ => Logic.I) interior_U hD.
have hMean := @gt_7_16_mean_subset_fubini R n U convex A A_U u D hDU x hx
  v a j hMass hA hj (count_signed _ hJM).
have hH0 p : 0 <= H p :=
  @gt_7_16_mean_time_envelope_nonnegative R n _ _ _ _ hs0 (inner_norm_nonnegative hX _) (hf _).
have hHpos : measure_almost_everywhere pair (partial_extended_nonnegative_locus (real_total_integrand (fun p => H p))).
  apply: (@measure_almost_everywhere_mono R _ pair hm _ _ _ (measure_almost_everywhere_true hm))=> p _.
  exists (H p)%:E; by split; [rewrite real_total_integrand_graph | rewrite lee_fin].
have [he _] := @nonnegative_measurable_function_integral R _ pair hm _ hHM hHpos.
have hPot' := (@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hUM).2 hPot.
pose C := dmax^+n/n%:R.
have hC := @real_total_integral_scale R T space hs _ _ C hPot'.
have hRev : measure_almost_everywhere space [set y | exists c d : R,
    is_measure_integral time (partial_product_horizontal_section (real_total_integrand (fun p => H p)) y) c%:E /\
    partial_function_graph (real_total_integrand (fun z : T =>
      C*(f z*real_power (NX (z-x)) (1-n%:R)))) y d%:E /\ c <= d].
  apply: (@measure_almost_everywhere_mono R T space hs _ _ _ hSB)=> y hy.
  have [k [hk hLe]] := @gt_7_16_mean_time_envelope_integral R n (NX (y-x)) dmax (f y)
    hn hs0 (introT andP (conj (inner_norm_nonnegative hX _) (hDist y hy))) (hf y).
  exists k,(C*(f y*real_power (NX (y-x)) (1-n%:R))); split.
  - have hCut := @gt_7_16_mean_time_envelope_support R n (NX (y-x)) dmax (f y)
      (inner_norm_nonnegative hX _) hs0.
    have hi := (@restricted_real_integral_cutoff_iff R R L1 hL1 I _ _ hIM).2
      (eq_ind_r (fun g => realI L1 g k) hk hCut).
    by apply: (measure_integral_graph_equivalent _ hi).
  split; first by rewrite real_total_integrand_graph.
  rewrite [f y * _]mulrC mulrA; exact: hLe.
have hUpper := @gt_7_16_reverse_section_bound R R T time space ht hs _ _ _ _ he (hCountF _ hHM) hC hRev.
have hRows : measure_almost_everywhere time [set t | exists s q : R,
    is_measure_integral avg (partial_product_vertical_section (real_total_integrand (fun p => J p)) t) s%:E /\
    is_measure_integral space (partial_product_vertical_section (real_total_integrand (fun p => H p)) t) q%:E /\
    `|s| <= q].
  apply: (@measure_almost_everywhere_mono R R time ht _ _ _ hTB)=> t /andP [ht0 ht1].
  have hMeas g : @is_borel_function MT M g ->
      is_measure_measurable_function space (real_total_integrand (fun y : T => g (t,y))).
    by move=> hg; apply: (@gt_7_14_borel_integrand R T space hs hS); exact: gt_7_16_mean_section_borel.
  have hMeasA g : @is_borel_function MT M g ->
      is_measure_measurable_function avg (real_total_integrand (fun y : T => g (t,y))).
    by move=> hg; apply: (@gt_7_14_borel_integrand R T avg hAvg hAvg_reg); exact: gt_7_16_mean_section_borel.
  have hBound : measure_almost_everywhere avg [set y | `|P (t,y)| <= B*dmax].
    apply: (@measure_almost_everywhere_mono R T avg hAvg _ _ _ hSA)=> y Ay.
    have hy := @A_U y Ay.
    exact: hMaj t y ht0 ht1 hy.
  have hDerBound : measure_almost_everywhere avg [set y | `|J (t,y)| <= P (t,y)].
    apply: (@measure_almost_everywhere_mono R T avg hAvg _ _ _ hSA)=> y Ay.
    have hy := @A_U y Ay.
    exact: hVal t y ht0 ht1 hy.
  have hJBound : measure_almost_everywhere avg [set y | `|J (t,y)| <= B*dmax].
    apply: (@measure_almost_everywhere_mono R T avg hAvg _ _ _ hSA)=> y Ay.
    have hy := @A_U y Ay.
    exact: le_trans (hVal t y ht0 ht1 hy) (le_trans (ler_norm _) (hMaj t y ht0 ht1 hy)).
  have hInv : 0 <= (t^+n.+1)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
  have hHBound : measure_almost_everywhere space [set y | `|H (t,y)| <= dmax*B*(t^+n.+1)^-1].
    apply: (@measure_almost_everywhere_mono R T space hs _ _ _ hSB)=> y hy.
    change (`|H (t,y)| <= dmax*B*(t^+n.+1)^-1).
    rewrite (ger0_norm (hH0 (t,y))) /gt_7_16_mean_time_envelope /=.
    case: (pselect (NX (y-x)/dmax <= t <= 1))=> hz.
    - rewrite total_scalar_cutoff_on //; apply: (@ler_wpM2r R _ hInv).
      exact: ler_pM (inner_norm_nonnegative hX _) (hf y) (hDist y hy) (hB y hy).
    rewrite total_scalar_cutoff_off //; exact: mulr_ge0 (mulr_ge0 (ltW hs0) hB0) hInv.
  have [s hsI] := @gt_finite_real_integral_of_bound R T avg hAvg _ v _ hMass (hMeasA _ hJB) hJBound.
  have [w hwI] := @gt_finite_real_integral_of_bound R T avg hAvg _ v _ hMass (hMeasA _ hPB) hBound.
  have [q hqI] := @gt_finite_real_integral_of_bound R T space hs _ vu _ hVolume (hMeas _ hHB) hHBound.
  have hwSub : is_measure_subset_integral Leb A (real_total_integrand (fun y : T => P (t,y))) w%:E.
    exact: (@restricted_integral_zero_extension_iff R T Leb hLeb A _ _ (euclidean_borel_measurable hAborel)).1 hwI.
  have hLe := @gt_7_16_mean_subset_spatial_envelope R n U A x dmax t f w q
    hUM convex hx A_U hs0 ht0 ht1 (fun y Ay => hDist y (@A_U y Ay)) hf hwSub hqI.
  exists s,q; split; first by apply: (measure_integral_graph_equivalent _ hsI).
  split; first by apply: (measure_integral_graph_equivalent _ hqI).
  exact: le_trans (@gt_7_16_mean_absolute_comparison _ _ _ _ hsI hwI hDerBound) (le_trans (ler_norm _) hLe).
have hLower := @gt_7_16_subset_segment_section_bound R R T time avg space ht hAvg hs
  _ _ _ _ hj (count_signed _ hJM) he (hCountF _ hHM) hRows.
have hTaken := le_trans hLower hUpper.
rewrite abse_EFin lee_fin in hTaken.
have ev : (u x-a/v)*v = -j.
  rewrite mulrBl [a/v*v]divfK ?gt_eqF // hMean; ring.
have hEq : `|u x-a/v|*v = `|j|.
  by move: (congr1 (fun t : R => `|t|) ev); rewrite normrM (ger0_norm (ltW hv)) normrN.
rewrite -(ler_pM2r hv) hEq.
have e : (dmax^+n/(n%:R*v))*b*v = C*b.
  rewrite /C invfM.
  have e0 : dmax^+n*((n%:R)^-1*v^-1)*b*v =
      (dmax^+n*(n%:R)^-1)*b*(v^-1*v) by ring.
  by rewrite e0 mulVf ?gt_eqF // mulr1.
by rewrite e.
Qed.
End MeanSubsetEstimate.
