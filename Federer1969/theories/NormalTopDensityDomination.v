(** Federer (1969), 4.5.8, p. 482: "We also see from 4.3.2 (1) that,
    for phi in D^n(R^n), T(phi) = [S restricted p^# phi](Y_{n+1}) =
    int <e_1,...,e_n, phi(x)> <S,p,x>(Y_{n+1}) dL^n x".  The domination
    in y (step L2b of PROGRESS.md), n = d + 1: if f_chi = 1 where
    f_phi <> 0, then |f_phi(y) <S,p,y>(b_(2^k) Y_{n+1})| <= B h(y) for
    L^n almost all y and all k, where B bounds |f_phi| and h is the
    L^n summable increasing limit of |f_chi| M<S restricted
    beta_(2^k),p,.> (4.3.2 (2), p. 438; monotone convergence, 2.4.7,
    p. 84).  Supplied proof detail. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  AlternatingForms CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentIntegrationCriterion NormalisedCurrentSealed NormalCurrentsUP
  FlatCurrentsUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureUpperIntegralMonotone MeasureUpperIntegralNonnegative
  MeasureUpperIntegralPositivePart MeasureIncreasingConvergence
  TotalExtendedLowerLimit PartialIncreasingLowerLimit
  PartialExtendedOrderLoci ExtendedRealOrderLimit StieltjesContinuityPoints
  SummableIncreasingLimits PartialFunctionUP PartialFunctionBasic
  SummableRealFunctionUP ExtendedRealOrderTopology
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP
  EuclideanLebesgueDimensions LipschitzUP SmoothTestSpaces
  SmoothTestEvaluation CurrentTestFormProduct CurrentContraction
  CurrentMassSealed MapSliceDefinition MapSliceSliceLaws MapSliceLocalFlat
  NormalTopCutoff NormalTopSlab NormalTopSlabForm NormalTopSliceBasic
  NormalTopCoefficient NormalTopForms NormalTopStatement
  NormalTopDensityTests NormalTopSliceNormal NormalTopDensityMass
  NormalTopDensityUpper NormalTopDensityFibre NormalTopDensityWeight
  NormalTopDensitySup NormalTopDensityInner NormalTopHeightIntegral
  NormalTopFunctional NormalTopIntegrable NormalTopSliceSupport
  VectorDaniellPairingMeasurability ContinuousRealIntegrandMeasurable
  RadonBorelRegularity RadonMeasureUP MeasureNonnegativeIntegral
  MeasureNonnegativeLowerIntegral MeasureIntegralAlmostEquality
  MeasureFiniteRealScaleIntegral SlicePropertiesIntegral MultivectorDualUP
  MultivectorDualSealed CurrentMultivectorDual CurrentZeroCovectorMaps
  NormalTopDensityCutoffBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopDensityDomination.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation DT m := (@current_test_space R h2 (n + 1) setT hU m).
Local Notation DTZ m := (@current_test_space R h2 n setT hV m).
Local Notation hE m := (@current_smooth_space_laws R h2 (n + 1) setT hU m).
Local Notation inc m := (smooth_test_inclusion (hE m)).
Local Notation contract0 m beta T :=
  (@current_contraction R h2 (n + 1) 0 m setT hU (inc 0 beta) T).
Local Notation rep m :=
  (@is_integration_representable_current R h2 (n + 1) m setT hU).
Local Notation var m P hP :=
  (@NormalisedCurrent.measure R h2 (n + 1) m setT hU P hP).
Local Notation lnormal S :=
  (@is_locally_normal_current R h2 (n + 1) setT hU n S).
Local Notation p := (@normal_top_projection R n).
Local Notation hp := (@normal_top_projection_lipschitz R n).
Local Notation slice T hT y :=
  (@map_slice R h2 (n + 1) n 0 setT hU p hp T hT y).
Local Notation M0 := (@CurrentMass.value R h2 (n + 1) 0 setT hU).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation Y := (@normal_top_height R n).
Local Notation ed m := (@MultivectorDual.evaluation R (R_n R (n + 1)) m).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation beta phi r := (@normal_top_density_test R h2 d phi r).

Variables (S : C n) (hS : lnormal S).
Hypothesis hRad : @normal_top_radon_hypotheses R h2 n S.
Local Notation hL := (normal_top_locally_flat hS).
Local Notation Zy y := (normal_top_slice hL y).
Local Notation bY r := (fun x : UT =>
  normal_top_slab_cutoff r.+1 (set_val x) * Y (set_val x)).
Local Notation Uh j y hR := (measure_upper_integral (var 0 (Zy y) hR)
  (real_total_integrand (fun x : UT =>
    (normal_top_slab_cutoff j (set_val x) * `|Y (set_val x)|)%R))).

(** Source for [normal_top_density_majorant]: if f_chi = 1 where
    f_phi <> 0, there is an L^n summable H with
    |f_phi(y) <S,p,y>(b_(2^k) Y_{n+1})| <= H(y) for L^n almost all y
    and all k: H = B h, B >= |f_phi|, h the increasing limit of
    |f_chi(y)| M<S restricted beta_(2^k),p,y> =
    f_chi(y)^2 ||<S,p,y>||(b_(2^k)(Y_{n+1}) |Y_{n+1}|), whose integrals
    M(Q restricted g_(2^k)) are bounded (4.3.2 (2), p. 438; monotone
    convergence, 2.4.7, p. 84), in the proof of Federer 4.5.8, p. 482.
    Supplied proof detail. *)
Lemma normal_top_density_majorant (phi chi : DTZ n) :
  (forall y, coef phi y != 0 -> coef chi y = 1) ->
  exists H : Z -> R, is_measure_summable Leb (real_total_integrand H) /\
    measure_almost_everywhere Leb [set y | forall k,
      `|coef phi y * normal_top_extension (Zy y) (bY (2 ^ k).-1)| <= H y].
Proof.
move=> hchi.
have [_ [B [hB0 hB]]] := normal_top_density_coefficient_baire phi.
pose f k y := (`|coef chi y|%:E * M0 (slice (contract0 n
  (beta chi (2 ^ k).-1) S) (hL (beta chi (2 ^ k).-1)) y))%E.
have hI k := normal_top_density_mass hS chi (2 ^ k).-1.
have [K0 hK0] := normal_top_density_weight_bound hS hRad chi.
have hA k := measure_almost_everywhere_and hLeb
  (normal_top_density_fibre hS chi (2 ^ k).-1)
  (normal_top_slice_represented hS).
have hk k : (2 ^ k).-1.+1 = (2 ^ k)%N by rewrite prednK // expn_gt0.
have hmon k : measure_almost_everywhere Leb (partial_extended_le_locus
    (partial_function_total (f k)) (partial_function_total (f k.+1))).
  apply: (measure_almost_everywhere_mono hLeb _
    (measure_almost_everywhere_and hLeb (hA k) (hA k.+1))).
  move=> y [[h1 hR] [h1' _]]; exists (f k y), (f k.+1 y).
  split=> //; split=> //; rewrite /f (h1 hR) (h1' hR) !hk.
  have [_ hle] := normal_top_height_upper_laws hR k.
  have hc : (0 <= `|coef chi y|%:E)%E by rewrite lee_fin.
  by apply: (lee_wpmul2l hc); apply: (lee_wpmul2l hc).
have hnn k : measure_almost_everywhere Leb
    (partial_extended_nonnegative_locus (partial_function_total (f k))).
  apply: (measure_almost_everywhere_mono hLeb _ (hA k)) => y [h1 hR].
  exists (f k y); split=> //; rewrite /f (h1 hR) hk.
  have [h0 _] := normal_top_height_upper_laws hR k.
  have hc : (0 <= `|coef chi y|%:E)%E by rewrite lee_fin.
  exact: (mule_ge0 hc (mule_ge0 hc h0)).
have [hinc [hgI hlim]] := measure_increasing_convergence hLeb
  (total_extended_lower_limit_specification f) (fun k => (hI k).1) hnn hmon.
pose h := total_extended_lower_limit f.
have hL0 : (measure_lower_integral Leb (partial_function_total h)
    <= K0%:E)%E.
  apply: (extended_increases_to_le_bound hlim) => k.
  rewrite (measure_lower_integral_unique
    (measure_lower_integral_specification _ _) (hI k).2.2).
  exact: hK0.
have hfin : (measure_upper_integral Leb (partial_function_total h)
    < +oo)%E.
  rewrite (measure_upper_integral_unique
    (measure_upper_integral_specification _ _) hgI.2.1).
  exact: le_lt_trans hL0 (ltry _).
have hBf := (measure_finite_upper_integral_consequences hLeb hfin).2.
have hC := measure_almost_everywhere_countable hLeb (countableP _)
  (fun k (_ : [set: nat] k) => hA k).
have hG := measure_almost_everywhere_and hLeb hinc
  (measure_almost_everywhere_and hLeb hBf
    (measure_almost_everywhere_and hLeb hC
      (normal_top_slice_fibre_null hS))).
have hfine : measure_almost_everywhere Leb [set y |
    h y = (fine (h y))%:E /\ 0 <= fine (h y) /\
    forall k, (f k y <= h y)%E].
  apply: (measure_almost_everywhere_mono hLeb _ hG).
  move=> y [[u [z [hu [hz hz']]]] [[a [ha hai]] [hF _]]].
  have hzy : h y = z by [].
  have hu0 : (0 <= u 0%N)%E.
    have [h1 hR] := hF 0%N I; rewrite -(hu 0%N) /f (h1 hR).
    have [h0 _] := normal_top_height_upper_laws hR 0%N.
    rewrite -(hk 0%N) in h0.
    have hc : (0 <= `|coef chi y|%:E)%E by rewrite lee_fin.
    exact: (mule_ge0 hc (mule_ge0 hc h0)).
  have hz0 := le_trans hu0 (extended_increases_to_upper hz' 0%N).
  have hza : z = a by rewrite -hz -ha.
  have [r [hzr hr]] : exists r : R, z = r%:E /\ 0 <= r.
    move: hai hz0; rewrite -hza; case: z {hz hza hz' hzy} => [r _|//|//].
    by rewrite lee_fin => hr; exists r.
  rewrite /= hzy hzr /=; split=> //; split=> // k.
  by rewrite -hzr (hu k); exact: extended_increases_to_upper.
exists (fun y => B * fine (h y)); split.
  have hLr : measure_lower_integral Leb (partial_function_total h) =
      (fine (measure_lower_integral Leb (partial_function_total h)))%:E.
    rewrite fineK // ge0_fin_numE ?(le_lt_trans hL0 (ltry _)) //.
    apply: (measure_lower_integral_nonnegative hLeb).
    apply: (measure_almost_everywhere_mono hLeb _ hfine) => y [hy [hy0 _]].
    by exists (h y); split=> //; rewrite hy lee_fin.
  have hgI' := hgI; rewrite hLr in hgI'.
  have hE : is_measure_integral Leb (real_total_integrand (fun y =>
      fine (h y))) (fine (measure_lower_integral Leb
        (partial_function_total h)))%:E.
    apply: (measure_integral_almost_equal hLeb hgI').
    apply: (measure_almost_everywhere_mono hLeb _ hfine) => y [hy _].
    by exists (h y); split=> //; apply/real_total_integrand_graph; rewrite -hy.
  by eexists; exact: (measure_finite_real_total_scale_integral hLeb B hE).
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hfine hG)).
move=> y [[hy [hy0 hfk]] [_ [_ [hF hN]]]] k.
case: (eqVneq (coef phi y) 0) => [->|hc0].
  by rewrite mul0r normr0 mulr_ge0.
have hc := hchi y hc0.
have [h1 hR0] := hF k I.
have hR : rep 0 (Zy y) := hR0.
have hN' : var 0 (Zy y) hR [set x : UT | p (set_val x) <> y] = 0%E := hN hR.
have hb := @normal_top_slice_cutoff_bound R h2 d S hS chi y hR
  ((2 ^ k).-1) hN' hc.
have hfk' := hfk k; rewrite /f (h1 hR) hc normr1 !mul1e hy in hfk'.
have := le_trans hb hfk'; rewrite lee_fin => hE.
by rewrite normrM; apply: ler_pM => //; exact: hB.
Qed.

End NormalTopDensityDomination.
