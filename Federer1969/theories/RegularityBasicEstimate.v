(** Federer (1969), 5.2.3, pp. 535–537, as used in 5.2.15, pp. 556–557:
    the basic estimate for a weak solution g on the ball U(b, R1) of
    a system with a Hölder continuous coefficient A whose oscillation
    on U(b, R1) is at most c/2, where c is an ellipticity bound of
    A(b), and with a bounded continuous source S. Gårding's estimate
    with uniform oscillation gives the coercivity constant c/2, and
    the basic estimate gives
    (c/2) |Dg|_{b,r} <= |S|_{b,R1}
       + (c/2)^(1/2) (2M)^(1/2) (R1 - r)^-1 |g|_{b,R1}. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp
  classical_sets constructive_ereal topology lra.
From Federer Require Import Hom Bilinear InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext EuclideanNormClosedBalls
  EuclideanBallVolume NormClassZeroTopology NormBoundedLinearTopology
  NormClassZeroArithmetic EllipticWeakRestrictedData
  BorelRegularMeasureUP MeasureUP MeasureBasic MeasureRestriction
  MeasureIntegralUP MeasureSubsetIntegral SummableRealFunctionUP
  MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic
  CoveringFamilyUP MetricClosedBalls SmoothCompactSet SymmetricForms
  SymmetricOperatorNorm CurrentMapDifferential RealPower RealPowerContinuity
  EllipticL2 EllipticSystemForms EllipticCoefficientContinuity
  EllipticCompactCoefficientEnergy EllipticGlobalFreeze EllipticTestExtension
  EllipticTestGradient EllipticCompactL2Norm EllipticL2PairingBound
  EllipticWeakSystems EllipticWeakEstimate FrozenSystemStatements
  BallL2Comparisons Federer5214Lemmas RegularityBallData.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityBasicEstimate.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NR := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation TY := (inner_metric_space hY).
Local Notation TH := (inner_metric_space hH).
Local Notation J := (@euclidean_inner_product R k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation hm := (euclidean_lebesgue_is_measure R m).
Local Notation D := (@current_map_differential R m k).
Local Notation U := (@metric_open_ball R T).
Local Notation B := (@metric_closed_ball R T).
Local Notation Yt g := (partial_function_total (fun x : T => (g x : TY))).
Local Notation Ht g := (partial_function_total (fun x : T => (g x : TH))).

(** Source for [regularity_test_compact_set]: a test in D(V, R^(n-m))
    of Federer 4.1.1, pp. 344–345, as used in 5.2.3, p. 535, vanishes
    off a compact index set of V. *)
Lemma regularity_test_compact_set (V : set X) (th : X -> Y) :
  is_elliptic_system_test V th ->
  exists K : smooth_compact_set GX V,
    forall x, ~ smooth_compact_carrier K x ->
      th x = 0 /\ D setT th x = 0.
Proof.
move=> [_ [K [hK [hKV hOff]]]].
have hG := elliptic_test_gradient_support hK hOff.
have hKN : @compact NT K.
  have h := continuous_compact
    (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hK.
  by rewrite image_id in h.
exists (@Build_smooth_compact_set R X NX GX V K hKV hKN)=> x hx.
by split; [exact: hOff|exact: hG].
Qed.

(** Source for [regularity_holder_coefficient_continuous]: a Hölder
    condition on A, Federer 5.2.1, p. 532, gives the continuity of
    the coefficient required in 5.2.3, p. 534. *)
Lemma regularity_holder_coefficient_continuous (S : set T)
    (A : X -> S_m H R^o 2) (delta h : R) :
  0 < delta -> elliptic_coefficient_holder_bound S A delta h ->
  is_elliptic_coefficient_continuous NX GH S A.
Proof.
move=> hd [h0 hA] x hx e he.
have hh1 : 0 < h + 1 by lra.
have [d hd0 hdb] := @real_power_local_bound R 0 delta (e / (h + 1))
  (lexx 0) hd (divr_gt0 he hh1).
exists d; split=> // y hy hyx.
have hb := hA y x hy hx.
apply: le_lt_trans hb _; rewrite lte_fin.
set z := mdist (y : T) (x : T).
have hz : z = NX (y - x) by [].
have hdy : 0 <= z by rewrite hz; exact: inner_norm_nonnegative.
have hpow : real_power z delta < e / (h + 1).
  have h1 := hdb z hdy.
  rewrite sub0r normrN ger0_norm // in h1.
  have h2 := h1 hyx.
  rewrite real_power_zero_base ?sub0r ?normrN in h2; last by rewrite gt_eqF.
  by rewrite ger0_norm ?real_power_nonnegative in h2.
have hpow0 := real_power_nonnegative z delta.
apply: le_lt_trans (_ : (h + 1) * real_power z delta < e).
  by rewrite ler_wpM2r // lerDl.
by rewrite -ltr_pdivlMl // mulrC.
Qed.

(** Source for [regularity_coefficient_norm_bound]: the bound
    ||A(x)|| <= M + c/2 on B(b, R1) when ||A(b)|| <= M and
    R1^delta h_delta(A) <= c/2, Federer 5.2.15, p. 556. *)
Lemma regularity_coefficient_norm_bound (A : X -> S_m H R^o 2) (b : T)
    (R1 delta h M e : R) :
  0 < delta -> elliptic_coefficient_holder_bound (B b R1) A delta h ->
  real_power R1 delta * h <= e ->
  (symmetric_operator_norm GH.1 NR (A b) <= M%:E)%E ->
  forall x, B b R1 x ->
    (symmetric_operator_norm GH.1 NR (A x) <= (M + e)%:E)%E /\
    (symmetric_operator_norm GH.1 NR (A b - A x)%R <= e%:E)%E.
Proof.
move=> hd [h0 hA] he hM x hx.
have hb0 : B b R1 b.
  by rewrite /metric_closed_ball /= mdistxx; exact: le_trans (mdist_ge0 b x) hx.
have hOsc : (symmetric_operator_norm GH.1 NR (A b - A x)%R <= e%:E)%E.
  apply: le_trans (hA b x hb0 hx) _; rewrite lee_fin.
  apply: le_trans he; rewrite mulrC; apply: ler_wpM2r=> //.
  apply: real_power_monotone=> //; first exact: mdist_ge0.
split=> //.
apply/symmetric_operator_norm_bound=> t ht.
have h1 := (symmetric_operator_norm_bound _ _ _ _).1 hM t ht.
have h2 := (symmetric_operator_norm_bound _ _ _ _).1 hOsc t ht.
have hEq : A x t = A b t - (A b - A x) t.
  by rewrite [(A b - A x) t]/= opprB addrC subrK.
rewrite hEq; apply: le_trans (ler_normB _ _) _.
exact: lerD.
Qed.

(** Source for [regularity_ball_compact_l2]: a field continuous on
    R^m has a finite square norm |F|_{b,r} of Federer 5.2.1,
    p. 532, by compactness of B(b, r). *)
Lemma regularity_ball_compact_l2 (V : lmodType R) (P : V -> V -> R)
    (hP : is_inner_product P) (F : X -> V) (b : T) (r : R) :
  norm_class_zero NX (inner_norm hP) setT F ->
  exists a : R, elliptic_ball_l2_norm b r
    (partial_function_total (fun x : T => (F x : inner_metric_space hP))) =
    a%:E.
Proof.
move=> hF.
pose K := @metric_closed_ball R NT b r.
have hK : @compact NT K := @euclidean_norm_closed_ball_compact R m b r.
have hBK : metric_open_ball b r `<=` K.
  move=> x hx; rewrite /K euclidean_norm_closed_ballE.
  have h : NX (b - x) < r := hx.
  by rewrite -opprB inner_normN in h; exact: ltW h.
exact: (@elliptic_continuous_field_compact_l2_finite R m V P hP setT K
  (metric_open_ball b r) F hK (fun _ _ => I) hBK hF).
Qed.

(** Source for [regularity_ball_basic_estimate]: Federer 5.2.3,
    pp. 535–537, applied in 5.2.15, p. 557, on U(b, R1) with
    lambda = 0, chi = 0, the source S, and the coercivity constant
    c/2 obtained from the uniform oscillation bound c/2 of A on
    B(b, R1); here V^2 = alpha(m) R1^m is the volume of U(b, R1). *)
Lemma regularity_ball_basic_estimate (A : X -> S_m H R^o 2)
    (S : X -> H) (g : X -> Y) (b : T) (r R1 c M delta h kappa sigma : R) :
  0 < r -> r < R1 -> 0 < c -> c <= M -> 0 < delta ->
  norm_class GX GY (U b R1) g 1%N ->
  0 <= kappa -> (forall x, U b R1 x -> NY (g x) <= kappa) ->
  0 <= sigma -> norm_class_zero NX NH (U b R1) S ->
  (forall x, U b R1 x -> NH (S x) <= sigma) ->
  is_strong_ellipticity_bound (A b) c ->
  (symmetric_operator_norm GH.1 NR (A b) <= M%:E)%E ->
  elliptic_coefficient_holder_bound (B b R1) A delta h ->
  real_power R1 delta * h <= c / 2 ->
  (forall theta, is_elliptic_system_test (U b R1) theta ->
    exists a : R,
      is_elliptic_energy (U b R1) A (D (U b R1) g) (D (U b R1) theta) a /\
      elliptic_ball_l2_pairing Q b R1 (Ht S) (Ht (D (U b R1) theta)) a%:E) ->
  let V := Num.sqrt (euclidean_unit_ball_volume R m * R1 ^+ m) in
  exists L : R, elliptic_ball_l2_norm b r (Ht (D (U b R1) g)) = L%:E /\
    c / 2 * L <= sigma * V +
      Num.sqrt (c / 2) * Num.sqrt (M + c / 2) * (kappa * V) / (R1 - r).
Proof.
move=> hr hrR hc hcM hd hg hk0 hk hs0 hS hSb hEll hAb hHol hSmall hEq V.
set Uo := U b R1.
have hR1 : 0 < R1 := lt_trans hr hrR.
have hc2 : 0 < c / 2 by rewrite divr_gt0.
have hOpen : @open NT Uo :=
  @norm_class_zero_domain_open R X Y NX NY GX Uo g (norm_class_continuous hg).
have hUB : Uo `<=` B b R1 by move=> x hx; exact: ltW.
have hCoef x (hx : Uo x) := regularity_coefficient_norm_bound hd hHol
  hSmall hAb (hUB x hx).
have hBound x : Uo x ->
    (symmetric_operator_norm GH.1 NR (A x) <= (M + c / 2)%:E)%E.
  by move=> hx; exact: (hCoef x hx).1.
have hHolU : elliptic_coefficient_holder_bound Uo A delta h.
  by split; [exact: hHol.1|move=> x y hx hy; exact: hHol.2 x y
    (hUB x hx) (hUB y hy)].
have hCont := regularity_holder_coefficient_continuous hd hHolU.
have hM' : c / 2 <= M + c / 2 by rewrite lerDr; exact: le_trans (ltW hc) hcM.
have hM0 : 0 <= M + c / 2 := le_trans (ltW hc2) hM'.
have hMeB : measure_measurable mu [set x : T | Uo x].
  exact: (borel_regular_open_measurable (euclidean_lebesgue_borel_regular R m)
    (@metric_open_ball_open R T b R1)).
have hn := measure_restrict_is_measure hm (metric_open_ball b R1).
have hYbasis := @coordinate_basisP R k.
have hTestL2 th : is_elliptic_system_test Uo th ->
    is_measure_measurable_function (measure_restrict mu Uo) (Yt th) /\
    exists a, elliptic_ball_l2_norm b R1 (Yt th) = a%:E.
  move=> hT.
  have hW := elliptic_test_whole_extension hT.
  have hC0 : norm_class_zero NX NY setT th := norm_class_continuous (hW.1 0%N).
  split; last exact: regularity_ball_compact_l2 hC0.
  exact: (@elliptic_ball_l2_from_class_zero R m Y _ hY setT th b R1
    (fun _ _ => I) hC0).
have hShift : is_elliptic_shifted_coercivity Uo A 0 (c / 2).
  move=> th hT.
  have [K hK] := regularity_test_compact_set hT.
  have [hRestr _] := elliptic_test_restricted_gradient hT.
  have hD0 := elliptic_gradient_hilbert_continuous (hT.1 1%N).
  have hDoff x : Uo x -> ~ smooth_compact_carrier K x -> D Uo th x = 0.
    by move=> hx hKx; rewrite -(hRestr x hx); exact: (hK x hKx).2.
  have [a ha] := @elliptic_compact_coefficient_energy_exists R m k Uo K A
    (D Uo th) (D Uo th) (M + c / 2) hM0 hBound hCont hD0 hD0 hDoff.
  have hOsc x : Uo x ->
      (symmetric_operator_norm GH.1 NR (A b - A x)%R <= (c / 2)%:E)%E.
    by move=> hx; exact: (hCoef x hx).2.
  have [s [hs hcs]] := @elliptic_global_freeze_bound R m k Uo A th b c
    (c / 2) a hMeB hT hEll hOsc ha.
  have [hThM [a0 ha0]] := hTestL2 th hT.
  have [s0 [hs0' _]] := @elliptic_l2_pairing_bound R T Y J hY k
    (@coordinate_basis R k) hYbasis _ hn _ _ a0 a0 hThM hThM ha0 ha0.
  exists a, s0, s; split; first exact: ha.
  split; first exact: hs0'.
  split; first exact: hs.
  have h2 : c - c / 2 = c / 2 by lra.
  by rewrite mul0r addr0 -h2.
have hInt x : Uo x -> norm_domain_interior NX Uo x.
  move=> hx.
  exact: (norm_domain_interior_neighbourhood GX Uo x).2
    (open_nbhs_nbhs (conj hOpen hx)).
pose z := fun _ : X => (0 : Y).
have hzC : norm_class_zero NX NY Uo z :=
  @norm_class_zero_constant R X Y NX NY GY Uo 0 hInt.
have hzb x : U b R1 x -> NY (z x) <= 0 by move=> _; rewrite inner_norm0.
have hgC : norm_class_zero NX NY Uo g := norm_class_continuous hg.
have hgL := @regularity_ball_lp2 R m Y J hY g b R1 kappa hR1 hk0 hgC hk.
have hSL := @regularity_ball_lp2 R m H Q hH S b R1 sigma hR1 hs0 hS hSb.
have hzL := @regularity_ball_lp2 R m Y J hY z b R1 0 hR1 (lexx 0) hzC hzb.
have [hgM [lg [hlg hlg0]]] := @elliptic_lp2_hilbert_data R T Y J hY
  (measure_restrict mu (metric_open_ball b R1)) hn (Yt g) hgL.
have [hSM [lS [hlS hlS0]]] := @elliptic_lp2_hilbert_data R T H Q hH
  (measure_restrict mu (metric_open_ball b R1)) hn (Ht S) hSL.
have [hzM [lz [hlz hlz0]]] := @elliptic_lp2_hilbert_data R T Y J hY
  (measure_restrict mu (metric_open_ball b R1)) hn (Yt z) hzL.
have hlgB : lg <= kappa * V.
  have hcb := elliptic_ball_l2_constant_bound hR1 hk0 hgM hk.
  by rewrite /elliptic_ball_l2_norm hlg lee_fin in hcb.
have hlSB : lS <= sigma * V.
  have hcb := elliptic_ball_l2_constant_bound hR1 hs0 hSM hSb.
  by rewrite /elliptic_ball_l2_norm hlS lee_fin in hcb.
have hlzB : lz = 0.
  have hcb := elliptic_ball_l2_constant_bound hR1 (lexx 0) hzM hzb.
  rewrite /elliptic_ball_l2_norm hlz lee_fin mul0r in hcb.
  by apply/eqP; rewrite eq_le hcb hlz0.
have hWeak : is_elliptic_weak_equation Uo A 0 (Ht S) (Yt z) g.
  move=> th hT.
  have [a [ha hpa]] := hEq th hT.
  have [hThM [a0 ha0]] := hTestL2 th hT.
  have [ag [hag _]] := @elliptic_l2_pairing_bound R T Y J hY k
    (@coordinate_basis R k) hYbasis _ hn _ _ lg a0 hgM hThM hlg ha0.
  have [az [haz hazb]] := @elliptic_l2_pairing_bound R T Y J hY k
    (@coordinate_basis R k) hYbasis _ hn _ _ lz a0 hzM hThM hlz ha0.
  have haz0 : az = 0.
    by apply/eqP; rewrite -normr_le0; rewrite hlzB mul0r in hazb.
  exists a, ag, a, az; split; first exact: ha.
  split; first exact: hag.
  split; first exact: hpa.
  split; first exact: haz.
  by rewrite haz0 mul0r !addr0.
have hSol : is_elliptic_weak_solution Uo A 0 (Ht S) (Yt z) g.
  split; first exact: hg.
  split; first exact: hSL.
  split; [exact: hzL|exact: hWeak].
have hsub : metric_open_ball b r `<=` Uo.
  by move=> x hx; exact: lt_trans hx hrR.
have hDgC := elliptic_gradient_hilbert_continuous hg.
have hDgM := @elliptic_ball_l2_from_class_zero R m H Q hH Uo (D Uo g) b r
  hsub hDgC.
have [hGfin _] := @elliptic_weak_solution_ball_estimate R m k Uo A 0 (c / 2)
  (M + c / 2) (Ht S) (Yt z) g b r R1 hOpen (ltW hc2) hM' hBound hCont hSol
  hShift hr hrR (fun x hx => hx).
have hG0 := elliptic_l2_norm_nonnegative
  (measure_restrict_is_measure hm (metric_open_ball b r)) hDgM.
have hGnum : elliptic_ball_l2_norm b r (Ht (D Uo g)) \is a fin_num.
  by rewrite ge0_fin_numE.
exists (fine (elliptic_ball_l2_norm b r (Ht (D Uo g)))).
split; first by rewrite fineK.
have hEst := @elliptic_weak_solution_finite_ball_estimate R m k Uo A 0
  (c / 2) (M + c / 2) (Ht S) (Yt z) g b r R1 hOpen (ltW hc2) hM' hBound
  hCont hSol hShift hr hrR (fun x hx => hx) _ lg lS lz (esym (fineK hGnum))
  hlg hlS hlz.
apply: le_trans hEst _.
rewrite hlzB mulr0 addr0; apply: lerD=> //.
apply: ler_wpM2r; first by rewrite invr_ge0 subr_ge0 ltW.
by apply: ler_wpM2l; first by rewrite mulr_ge0 ?sqrtr_ge0.
Qed.
End RegularityBasicEstimate.
