(** Giusti (2003), section 10.2, equations (10.21)–(10.22).
    Restrict the weak coordinate derivatives of every retained
    order to a common half-ball and bound their quadratic norms
    by the starting gradient moment of the unit half-cube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP SummableRealFunctionUP
  RestrictedFunctionMeasurability FiniteBorelProductRestriction EllipticFrozenProductMeasurable
  MeasurableTotalBasic BorelFunctionBasic RealMetricBackground TotalScalarMeasurability TotalScalarCutoff
  TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower GradientKernelConvolution RadialHolderExtensionPolar
  SymmetricMultiIndices SymmetricIndexBounds SymmetricMonomials.
From GT2001 Require Import WeakDerivative SobolevLocalIntegrability MollificationLpRestriction.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryTangentialDerivativeIteration
  BoundaryCaccioppoliIteration BoundarySummedDerivativeEnergy BoundaryWeakDerivativeRestriction BoundaryRoundPatchMeasure.
From Giusti2003 Require Import BoundaryHalfCubeBallInclusions BoundarySummedDerivativeLp BoundaryMollificationRestriction
  BoundaryReflectionLipschitzWeak BoundaryMultiindexSuccessor.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfCubeScalarEnergy.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation QI r := (@giusti_10_7_half_cube_interior R n r).
Local Notation U r := [set x : E | NX x < r /\ 0 < x ord0].
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation e := (@coordinate_basis R m).
Local Notation coord F i j := (fun x : X => F x (e i) j).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hM W := (measure_restrict_is_measure hm W).
Local Notation I W f b := (is_measure_integral (mu W) (real_total_integrand f) b%:E).
Local Notation M W f := (@is_measure_measurable_function R E ST (mu W) (total_scalar_function f)).
Local Notation L W f := (total_scalar_lp (mu W) (2:R)%:E f).
Local Notation N W f := (finite_total_scalar_lp_norm (mu W) (2:R)%:E f).
Local Notation sq F := (fun x : X => (NH (F x))^+2).
Variables (A : S_m H R^o 2) (M0 c a : R).
Hypotheses (hMC : 0 < M0) (hc : 0 < c) (ha : 0 < a) (ha1 : a < 1)
  (hA : (symmetric_operator_norm GH.1 NS A <= M0%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A (@euclidean_rank_one_hom R m k v w) (@euclidean_rank_one_hom R m k v w)).
Local Notation TD0 u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => @giusti_10_20_full_cube R n (a^+j*1)) 0%N u F).
Local Notation coeffCount := (((n * k + n * m * k)%N)%:R : R).
Local Notation normalCoeff := (c^-1*(k%:R*(coeffCount*M0))).
Local Notation Cn := ((2*normalCoeff^+2+1)*n%:R).
Local Notation normalOrder alpha := (symmetric_multi_head (symmetric_indices_unbound alpha)).
Variable d : nat.
Local Notation r := (a^+d.+1).
Lemma giusti_10_22_common_ball_radius : 0 < r.
Proof. by rewrite exprn_gt0. Qed.
Local Notation hR := giusti_10_22_common_ball_radius.
Local Notation hU := (@giusti_3_4_open_upper_interior R n r hR).

Theorem giusti_10_22_unit_half_cube_scalar_energies :
  exists C : R, 0 <= C /\ forall (u : X -> Y) (F : X -> H) b,
    TD0 u F -> I (Q 1) (sq F) b ->
    forall i j, exists G : forall q, symmetric_indices m q -> X -> R,
      (forall q alpha, (q <= d)%N ->
        has_weak_derivative hU alpha (coord F i j) (@G q alpha) /\
        L (U r) (@G q alpha) /\ N (U r) (@G q alpha) <= C*real_power b (2:R)^-1) /\
      (forall alpha : symmetric_indices m 0, @G 0%N alpha = coord F i j).
Proof.
have [Ct [hCt hTopo]] := @giusti_10_21_half_cube_multiindex_energy R n k A M0 c a hMC hc ha ha1 hA hRank.
pose K q := (\sum_(alpha : symmetric_indices m q) Cn^+(normalOrder alpha)) *
  (@giusti_10_21_caccioppoli_constant R a Ct q/a^+(2*q)).
pose K0 q := if q is 0%N then 1 else K q.
have h2 : 0 <= (2:R) by rewrite ler0n.
have hn : 0 <= (n%:R : R) by rewrite ler0n.
have hCn : 0 <= Cn := mulr_ge0 (addr_ge0 (mulr_ge0 h2 (sqr_ge0 _)) ler01) hn.
have hK0 q : 0 <= K0 q.
  case: q=> [|q]; first exact: ler01.
  rewrite /K0 /K; apply: mulr_ge0.
  - by apply: sumr_ge0=> i _; exact: exprn_ge0 _ hCn.
  exact: divr_ge0 (@giusti_10_21_caccioppoli_constant_nonnegative R a Ct hCt q.+1) (exprn_ge0 _ (ltW ha)).
pose C := \sum_(q < d.+1) real_power (K0 q) (2:R)^-1.
have hC : 0 <= C by apply: sumr_ge0=> i _; exact: real_power_nonnegative.
exists C; split=> // u F b hData hb i j.
have hB0 : 0 <= b.
  by move: (@total_integral_nonnegative R E (mu (Q 1)) _ _ (hM (Q 1))
    (fun x => sqr_ge0 (NH (F x))) hb); rewrite lee_fin.
have hCq q : (q <= d)%N -> real_power (K0 q) (2:R)^-1 <= C.
  move=> hq.
  have hqi : (q < d.+1)%N by rewrite ltnS.
  pose qi : 'I_d.+1 := Ordinal hqi.
  rewrite /C (bigD1 qi) //=.
  have hSum : 0 <= \sum_(v < d.+1 | v != qi) real_power (K0 v) (2:R)^-1.
    by apply: sumr_ge0=> v _; exact: real_power_nonnegative.
  by rewrite -{1}[real_power (K0 q) (2:R)^-1]addr0; exact: lerD (lexx _) hSum.
have hQ r0 (hr0 : 0 < r0) : measure_measurable Leb (Q r0) := (@giusti_10_7_half_cube_volume R n r0 hr0).1.
have eU : half `&` [set x : E | NX x < r] = U r.
  by apply/seteqP; split=> x [hx hy]; split.
have [_ [hUM [mass [hm0R hmE]]]] := @giusti_10_3_round_half_patch_measure R n r hR.
rewrite eU in hUM hmE.
have hBall : U r `<=` Q r := @giusti_10_22_half_ball_in_half_cube R n r.
have hAq q : (q <= d)%N -> r <= a^+q.+1.
  move=> hq; have e0 : d.+1 = (q.+1+(d-q))%N by rewrite addSn addnC subnK.
  have h := @ler_wpM2l R (a^+q.+1) (exprn_ge0 _ (ltW ha)) _ _
    (@exprn_ile1 R (d-q) a (ltW ha) (ltW ha1)).
  by rewrite -exprD -e0 mulr1 in h.
have hSub q (hq : (q <= d)%N) : U r `<=` Q (a^+q.+1).
  exact: subset_trans hBall (@giusti_10_7_half_cube_nested R n _ _ (hAq q hq)).
have hUnit : U r `<=` Q 1.
  exact: subset_trans hBall (@giusti_10_7_half_cube_nested R n r 1 (@exprn_ile1 R d.+1 a (ltW ha) (ltW ha1))).
have hRestrict W f : measure_measurable Leb W -> U r `<=` W ->
    L W f -> L (U r) f /\ N (U r) f <= N W f.
  move=> hWM hUW hf.
  have [hF eF] := @gt_7_2_zero_extension_lp_isometry R E Leb hm 2 (ler1n R 2) W hWM f hf.
  have h := @giusti_3_6_mollification_restriction_bound R E Leb hm 2 (ler1n R 2) (U r) hUM
    (@total_scalar_cutoff R E W f) f hF (fun x hx => @total_scalar_cutoff_on R E W f x (hUW x hx)).
  by rewrite eF in h.
have hSqr (G : X -> H) (x : X) : (coord G i j x)^+2 <= sq G x.
  have h : `|coord G i j x|^+2 <= sq G x.
    rewrite (ler_sqr (normr_ge0 _) (inner_norm_nonnegative hH (G x))).
    exact: (@hom_entry_le_norm R m k (G x) i j).
  by rewrite -normrX (ger0_norm (sqr_ge0 (coord G i j x))) in h.
have hEntry W g (Kj : R) b0 :
    M W g -> I W (fun x => b0 x) Kj -> (forall x, (g x)^+2 <= b0 x) ->
    L W g /\ N W g <= real_power Kj (2:R)^-1.
  exact: (@giusti_10_22_ltwo_of_dominating_moment R E (mu W) (hM W) g b0 Kj).
have [hW1 [psi [a0 [b1 [aj [bj [_ [hF _]]]]]]]] := hData.
have eHalf : half `&` @giusti_10_20_full_cube R n 1 = Q 1 :=
  @giusti_10_20_full_cube_half R n 1 ltr01.
have hQH : Q 1 `<=` half by rewrite -eHalf; move=> x hx; exact: hx.1.
have hFM := @measurable_function_for_restricted_measure R E HT (mu half) (hM half) (Q 1) _ hF.1.
rewrite (@measure_restrict_nested_subset R E Leb half (Q 1) hQH) in hFM.
have hF0 : M (Q 1) (coord F i j).
  apply: (@real_total_scalar_measurable R E (mu (Q 1)) (hM (Q 1))).
  exact: (@measurable_total_borel_postcomposition R E HT RT (mu (Q 1)) (hM (Q 1)) F _ hFM
    (continuous_borel_function (@elliptic_hom_entry_continuous R m k i j))).
have [hL0 hN0] := @hEntry (Q 1) (coord F i j) b (sq F) hF0 hb (hSqr F).
have [hL hN] := @hRestrict (Q 1) (coord F i j) (hQ 1 ltr01) hUnit hL0.
have hLoc := @gt_7_22_lp_locally_integrable R m (U r) 2 mass (coord F i j)
  ltac:(by change (is_true ((1%:R : R) < 2%:R)); rewrite ltr_nat) hm0R hmE hL.
pose J := {q : nat & symmetric_indices m q}.
have hEx (z : J) : exists g : X -> R,
    (projT1 z = 0%N -> g=coord F i j) /\
    ((projT1 z <= d)%N ->
      has_weak_derivative hU (projT2 z) (coord F i j) g /\
      L (U r) g /\ N (U r) g <= C*real_power b (2:R)^-1).
  case: z=> [q alpha]; case: q alpha=> [|q] alpha /=.
  - exists (coord F i j); split=> // _; split.
    + exact: (@giusti_10_22_zero_weak_derivative R m (U r) hU alpha _ hUM hLoc hL).
    split=> //; apply: le_trans hN (le_trans hN0 _).
    have h := @ler_wpM2r R _ (real_power_nonnegative b (2:R)^-1) _ _ (hCq 0%N (leq0n _)).
    by rewrite /K0 real_power_one_base mul1r in h.
  case: (leqP q.+1 d)=> hqd.
  - have hOne := @hTopo 1 ltr01 u F b q.+1 (ltn0Sn q) hData hb.
    rewrite !mulr1 !expr1 in hOne.
    have [Z [bq [hDer [hInt hBQ]]]] := hOne.
    pose g := coord (Z alpha) i j.
    exists g; split; first by [].
    move=> _; split.
    + exact: (@giusti_10_3_weak_derivative_restrict R m (U r) (Q (a^+q.+2)) hU (QI (a^+q.+2))
        (hSub q.+1 hqd) q.+1 alpha _ _ (hDer alpha i j)).
    have [_ [hMeas _] _] := hDer alpha i j.
    have hGM : M (Q (a^+q.+2)) g := @real_total_scalar_measurable R E _ (hM _) _ hMeas.
    have hDom x : (g x)^+2 <= \sum_beta (sq (Z beta) x).
      rewrite (bigD1 alpha) //.
      have hSum : 0 <= \sum_(beta | beta != alpha) sq (Z beta) x.
        by apply: sumr_ge0=> beta _; exact: sqr_ge0.
      apply: le_trans (hSqr (Z alpha) x) _.
      by rewrite -{1}[sq (Z alpha) x]addr0; exact: lerD (lexx _) hSum.
    have [hg hG] := @hEntry _ g bq _ hGM hInt hDom.
    have [hg' hRE] := @hRestrict (Q (a^+q.+2)) g (hQ _ (exprn_gt0 _ ha)) (hSub q.+1 hqd) hg.
    split=> //; apply: le_trans hRE (le_trans hG _).
    have hSqN x : 0 <= \sum_beta (sq (Z beta) x).
      by apply: sumr_ge0=> beta _; exact: sqr_ge0.
    have hbq0 : 0 <= bq.
      move: (@total_integral_nonnegative R E _ _ _ (hM _) hSqN hInt).
      by rewrite lee_fin.
    have hM0 : 0 < (2:R)^-1 by rewrite invr_gt0 ltr0n.
    have hBound0 : bq <= K0 q.+1*b.
      by rewrite /K0 /K -mulrA; exact: hBQ.
    apply: le_trans (@real_power_monotone R bq _ _ hbq0 hBound0 hM0) _.
    rewrite real_power_product ?hK0 ?hB0 //.
    exact: (@ler_wpM2r R _ (real_power_nonnegative _ _) _ _ (hCq q.+1 hqd)).
  by exists (fun _ => 0); split=> //; rewrite (ltn_geF hqd).
have [T0 hT0] := choice hEx.
exists (fun q alpha => T0 (existT _ q alpha)); split.
- by move=> q alpha hqd; exact: (hT0 (existT _ q alpha)).2 hqd.
by move=> alpha; exact: (hT0 (existT _ 0%N alpha)).1 erefl.
Qed.
End BoundaryHalfCubeScalarEnergy.
