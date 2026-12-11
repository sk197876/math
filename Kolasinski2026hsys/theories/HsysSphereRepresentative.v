(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 3.6 (lem:sphere), end of the third paragraph: "Hence the
    integration in polar coordinates [Fed69, 3.2.13] shows that u = ũ at
    H^{n-1} almost all points of ∂U(0, t) and
    ∫_{∂U(0,t)} |Du|^n dH^{n-1} < ∞ for L^1 almost all t ∈ J."

    Both assertions follow from [hsys_polar_ball] (Federer 3.2.13,
    p. 251): the first is applied to the characteristic function of
    {x : u(x) ≠ ũ(x)}, which vanishes L^n almost everywhere
    ([hsys_representative_ae]); a nonnegative function with integral 0
    vanishes almost everywhere (Federer 2.4.11 context, 2.4.6). The
    second is applied to |Du|^n, which is L^n ⌞ U summable by 3.1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates InnerNorm
  InnerProductUP HilbertFormCompactness InnerMetric HomInner
  EuclideanHomInnerCharts ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionBasic PartialExtendedOrderLoci MeasureUP MeasureBasic
  MeasureAlmostUP RealTotalCharacteristicBounds
  MeasureAlmostBasic MeasureRestriction MeasureIntegralUP
  MeasureIntegralAlmostEquality MeasureNonnegativeZero
  RadialHolderExtensionPolar AdmissibleDeformationRectifiableRestriction
  SummableRealFunctionUP BorelFunctionUP EuclideanLebesgueDimensions
  LebesgueScalarMeasure HausdorffMeasure EuclideanSphereMeasurable.
From Kolasinski2026 Require Import HsysNotation HsysWeakSolution
  HsysPushSetting HsysPushSummable HsysSphereValues HsysSphereTestStatement
  HsysSpherePolar HsysSphereAe HsysSphereTrace.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [hsys_restrict_almost_on]: Federer 2.3.1, p. 72: a
    property holding μ ⌞ A almost everywhere holds μ almost everywhere
    on A. *)
Lemma hsys_restrict_almost_on (R : realType) (T : choiceType)
    (mu : set T -> \bar R) (A P : set T) :
  measure_almost_everywhere (measure_restrict mu A) P ->
  measure_almost_everywhere_on mu A P.
Proof.
by rewrite /measure_almost_everywhere_on /measure_almost_everywhere
  /measure_restrict setDE.
Qed.

Section SphereRepresentative.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation HXZ := (real_norm_metric_space
  (inner_norm_real_norm (hom_inner_productP hX hZ heX))).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation HM := (@hausdorff_measure R T (n - 1)).
Local Notation U := (hsys_ball 0 1 : set T).
Local Notation J := (@hsys_interval_J R).

Variables (h : R) (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z).
Hypothesis hn2 : (2 <= n)%N.
Hypothesis hW : hsys_weak_solution h H u Du.
Hypothesis hu : is_borel_function (u : T -> TZ).
Hypothesis hDu : is_borel_function (Du : T -> HXZ).

(** Source for [hn]: 0 < n, since 2 <= n (3.1). *)
Let hn : (0 < n)%N := ltnW hn2.
(** Source for [hLm]: Federer 2.6.5, pp. 119–120: L^n is a measure. *)
Let hLm : is_measure Leb := euclidean_lebesgue_is_measure R n.
(** Source for [hlam]: Federer 2.1.2, p. 54: L^n ⌞ U(0, 1) is a measure. *)
Let hlam : is_measure (measure_restrict Leb U) :=
  measure_restrict_is_measure hLm U.
(** Source for [hL1m]: Federer 2.5.17, p. 111: L^1 is a measure. *)
Let hL1m : is_measure L1 := lebesgue_scalar_is_measure R.
(** Source for [hL1J]: Federer 2.1.2, p. 54: L^1 ⌞ J is a measure. *)
Let hL1J : is_measure (measure_restrict L1 J) :=
  measure_restrict_is_measure hL1m J.
(** Source for [hHm]: Federer 2.10.2(1), p. 171: H^{n-1} is a measure. *)
Let hHm : is_measure HM := hausdorff_measure_is_measure _ _.

(** Source for [hsys_sphere_power_summable]: Kolasiński (2026), proof of
    3.6, third paragraph: ∫_{∂U(0,t)} |Du|^n dH^{n-1} < ∞ for L^1
    almost all t ∈ J, by 3.1 and the integration in polar coordinates
    (Federer 3.2.13, p. 251). *)
Lemma hsys_sphere_power_summable :
  measure_almost_everywhere_on L1 J [set t | exists a : R,
    is_measure_integral (measure_restrict HM (hsys_sphere t))
      (real_total_integrand (fun x => hsys_hom_norm (Du x) ^+ n)) a%:E].
Proof.
have hP := hsys_push_hypotheses_of_weak_solution hn hW hu hDu (lexx 1).
have [a ha] := hsys_push_summable hP.
have [hae _] := hsys_polar_ball hn ha.
apply/measure_almost_everywhere_on_implication.
apply: (measure_almost_everywhere_mono hL1m _
  ((measure_almost_everywhere_on_implication _ _ _).1 hae)).
by move=> t ht hJ; eexists; exact: ht hJ.
Qed.

(** Source for [hsys_sphere_representative_ae]: Kolasiński (2026), proof
    of 3.6, third paragraph: u = ũ at H^{n-1} almost all points of
    ∂U(0, t) for L^1 almost all t ∈ J; here ũ is any map whose value at x
    is the approximate limit of u at x whenever this limit exists. *)
Theorem hsys_sphere_representative_ae (ut : X -> Z) :
  (forall x y, hsys_approximate_limit u x y -> ut x = y) ->
  measure_almost_everywhere_on L1 J [set t |
    measure_almost_everywhere_on HM (hsys_sphere t) [set x | u x = ut x]].
Proof.
move=> hut.
have hrep := hsys_representative_ae hu hut.
pose G := fun x : X => if `[< u x <> ut x >] then 1 else (0 : R).
have hG : forall x, 0 <= G x by move=> x; rewrite /G; case: asboolP.
have hG0 : is_measure_integral (measure_restrict Leb U)
    (real_total_integrand G) 0%:E.
  apply: (measure_integral_almost_equal hlam (hsys_zero_integral hlam)).
  apply: (measure_almost_everywhere_mono hlam _
    (measure_restrict_almost_everywhere hLm _ hrep)) => x /= hx.
  exists 0%:E; split; first exact/real_total_integrand_graph.
  apply/real_total_integrand_graph; rewrite /G.
  by case: asboolP.
have [haeG hpol] := hsys_polar_ball hn hG0.
pose sG := hsys_sphere_integral G.
have hpos : measure_almost_everywhere (measure_restrict L1 J)
    (partial_extended_nonnegative_locus (real_total_integrand sG)).
  apply: (measure_almost_everywhere_mono hL1J _
    (hsys_almost_on_restrict haeG)) => r hr.
  exists (sG r)%:E; split; first exact/real_total_integrand_graph.
  exact: total_integral_nonnegative (measure_restrict_is_measure hHm _) hG hr.
have hzero := nonnegative_integral_zero_almost_equal hL1J hpol hpos.
apply: hsys_restrict_almost_on.
have hboth := measure_almost_everywhere_and hL1J hzero
  (hsys_almost_on_restrict haeG).
apply: (measure_almost_everywhere_mono hL1J _ hboth) => r [[y [hy1 hy2]] hr].
have hs0 : hsys_sphere_integral G r = 0.
  move: hy1 => /real_total_integrand_graph hy1.
  by apply: EFin_inj; rewrite hy1 -hy2.
rewrite /= hs0 in hr.
have hS := measure_restrict_is_measure hHm (hsys_sphere (n := n) r).
have hz := nonnegative_integral_zero_almost_equal hS hr
  (real_total_nonnegative_almost hS hG).
rewrite /measure_almost_everywhere_on.
apply: (measure_null_subset hHm _ hz) => x [hxS hx].
split=> // [[z [/real_total_integrand_graph hz1 hz2]]].
move: hz1; rewrite /G; case: asboolP => // _ hz1.
have h10 : (1 : R) = 0 by apply: EFin_inj; rewrite hz1 -hz2.
by have := oner_neq0 R; rewrite h10 eqxx.
Qed.

End SphereRepresentative.
