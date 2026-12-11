(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 3.6 (lem:sphere), second paragraph: "By the integration in
    polar coordinates [Fed69, 3.2.13], f_g is L^1 ⌞ J summable, and the
    right-hand side of 3.6(1) equals ∫_J ϱ f_g dL^1"; and the third
    paragraph, "the integration in polar coordinates [Fed69, 3.2.13]
    shows that u = ũ at H^{n-1} almost all points of ∂U(0, t) and
    ∫_{∂U(0,t)} |Du|^n dH^{n-1} < ∞ for L^1 almost all t ∈ J".

    The common form used for all these applications is [hsys_polar_ball]:
    if G is L^n ⌞ U summable, U = U(0, 1), then for L^1 almost all
    r ∈ J = {s : 0 < s < 1} the function G is H^{n-1} ⌞ ∂U(0, r)
    summable, and the function

      [r ↦ ∫_{∂U(0,r)} G dH^{n-1}]

    is L^1 ⌞ J summable with integral ∫_U G dL^n. It is Federer 3.2.13,
    p. 250, first display ([polar_sphere_integral_formula]), applied to
    the zero extension of G outside U (Federer 2.4.10, p. 85, and 2.5.10,
    p. 101, for the passage between restricted measures and zero
    extensions). The integral over ∂U(0, r) is the upper integral of
    Federer 2.4.2, p. 81, with respect to H^{n-1} ⌞ ∂U(0, r), the
    convention of β_ρ in HsysSphereValues.v. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealMetricBackground
  ExtendedRealOrderTopology PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic MeasureRestriction MeasureIntegralUP
  MeasureIntegralBounds MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality
  MeasureSubsetIntegral RestrictedIntegralIdentity
  MeasureSummableFiniteValues SummableRealFunctionUP BorelRegularMeasureUP
  TopologicalBorel EuclideanLebesgueDimensions LebesgueScalarMeasure
  RealOpenIntervals LebesgueIntervalCharacteristics HausdorffMeasure
  HausdorffClosedCoverAgreement
  EuclideanSphereMeasurable RadialSphereIntegral PolarSphereFormula.
From Kolasinski2026 Require Import HsysWeakSolution HsysPushSetting
  HsysSphereValues HsysSphereTestStatement.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ZeroExtension.
Variables (R : realType) (T : Type).

(** Source for [hsys_zero_extension_total]: Federer 2.4.10, p. 85: the
    zero extension f_A of a total real function f outside A is the total
    function equal to f on A and to 0 elsewhere. *)
Lemma hsys_zero_extension_total (A : set T) (f : T -> R) x y :
  partial_function_graph (partial_function_zero_extension
    (0 : extended_real_line R) A (real_total_integrand f)) x y <->
  partial_function_graph (real_total_integrand
    (fun z => if `[< A z >] then f z else 0)) x y.
Proof.
rewrite partial_function_zero_extension_graph.
have -> : partial_function_graph (real_total_integrand
    (fun z => if `[< A z >] then f z else 0)) x y <->
  (if `[< A x >] then f x else 0)%:E = y by exact: real_total_integrand_graph.
case: (asboolP (A x)) => hx; split.
- by case=> [[_ /real_total_integrand_graph]|[]].
- by move=> hy; left; split=> //; exact/real_total_integrand_graph.
- by case=> [[]|[_ ->]].
- by move=> <-; right.
Qed.

End ZeroExtension.

Section SpherePolar.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).
Local Notation HM := (@hausdorff_measure R T (n - 1)).
Local Notation U := (hsys_ball 0 1 : set T).
Local Notation J := (@hsys_interval_J R).

(** Source for [hsys_sphere_integral]: Kolasiński (2026), proof of 3.6:
    the integral ∫_{∂U(0,r)} G dH^{n-1} of a real function G over the
    sphere, as the upper integral of Federer 2.4.2, p. 81, with respect
    to H^{n-1} ⌞ ∂U(0, r) (Federer 2.10.2, p. 171, and 2.1.2, p. 54);
    f_g(t) and β_ρ(g) of 3.6 are of this form. *)
Definition hsys_sphere_integral (G : X -> R) (r : R) : R :=
  fine (measure_upper_integral (measure_restrict HM (hsys_sphere r))
    (real_total_integrand G)).

(** Source for [hLm]: Federer 2.6.5, pp. 119–120: L^n is a measure. *)
Let hLm : is_measure Leb := euclidean_lebesgue_is_measure R n.
(** Source for [hHm]: Federer 2.10.2(1), p. 171: H^{n-1} is a measure. *)
Let hHm : is_measure HM := hausdorff_measure_is_measure T (n - 1).
(** Source for [hL1]: Federer 2.5.17, p. 111: L^1 is a measure. *)
Let hL1 : is_measure L1 := lebesgue_scalar_is_measure R.

(** Source for [hsys_ball_lebesgue_measurable]: Federer 2.2.3, p. 62,
    and 2.6.5, p. 120: the open ball U(0, r) of R^n is L^n measurable. *)
Lemma hsys_ball_lebesgue_measurable (r : R) :
  measure_measurable Leb (hsys_ball 0 r : set T).
Proof.
exact: borel_regular_borel_measurable hLm (euclidean_lebesgue_borel_regular R n)
  _ (hsys_ball_borel n r).
Qed.

(** Source for [hsys_sphere_hausdorff_measurable]: Federer 2.10.1,
    p. 169, and 2.2.3, p. 62: the closed sphere ∂U(0, r) is H^{n-1}
    measurable. *)
Lemma hsys_sphere_hausdorff_measurable (r : R) :
  measure_measurable HM (hsys_sphere r : set T).
Proof. exact: euclidean_norm_sphere_hausdorff_measurable. Qed.

(** Source for [hsys_interval_J_measurable]: Federer 2.2.3, p. 62, and
    2.5.17, p. 111: the open interval J is L^1 measurable. *)
Lemma hsys_interval_J_measurable : measure_measurable L1 J.
Proof.
have -> : (J : set R) = `]0, 1[.
  by apply/seteqP; split=> s; rewrite /= in_itv.
exact: lebesgue_open_interval_measurable.
Qed.

(** Source for [hsys_sphere_in_ball]: ∂U(0, r) ⊆ U(0, 1) for r < 1. *)
Lemma hsys_sphere_in_ball (r : R) : r < 1 -> hsys_sphere r `<=` U.
Proof. by move=> hr x hx; rewrite /hsys_ball /= subr0 hx. Qed.

(** Source for [hsys_sphere_off_ball]: ∂U(0, r) ∩ U(0, 1) = ∅ for
    1 < r. *)
Lemma hsys_sphere_off_ball (r : R) (x : X) :
  1 < r -> hsys_sphere r x -> ~ U x.
Proof.
move=> hr hx; rewrite /hsys_ball /= subr0 hx => h1.
by have := lt_trans hr h1; rewrite ltxx.
Qed.

Variable G : X -> R.

(** Source for [hsys_sphere_integral_value]: Federer 2.4.2, p. 81: if G
    is H^{n-1} ⌞ ∂U(0, r) summable with integral c, then
    ∫_{∂U(0,r)} G dH^{n-1} = c. *)
Lemma hsys_sphere_integral_value (r c : R) :
  is_measure_integral (measure_restrict HM (hsys_sphere r))
    (real_total_integrand G) c%:E ->
  hsys_sphere_integral G r = c.
Proof. exact: hsys_upper_integral_value. Qed.

(** Source for [hsys_polar_ball]: Federer 3.2.13, p. 250, first display
    ([polar_sphere_integral_formula]), in the form used in the proof of
    Kolasiński (2026), 3.6: if G is L^n ⌞ U summable with integral a,
    then G is H^{n-1} ⌞ ∂U(0, r) summable for L^1 almost all r ∈ J, and
    [r ↦ ∫_{∂U(0,r)} G dH^{n-1}] is L^1 ⌞ J summable with integral a.
    The polar formula is applied to the zero extension G_U of G outside
    U (Federer 2.4.10, p. 85); its inner integrals are finite for L^1
    almost all r > 0 (Federer 2.4.2, summability), they equal the
    integrals of G for r ∈ J, since ∂U(0, r) ⊆ U, and vanish for r > 1,
    since ∂U(0, r) ∩ U = ∅. *)
Theorem hsys_polar_ball (a : R) : (0 < n)%N ->
  is_measure_integral (measure_restrict Leb U) (real_total_integrand G) a%:E ->
  measure_almost_everywhere_on L1 J [set r |
    is_measure_integral (measure_restrict HM (hsys_sphere r))
      (real_total_integrand G) (hsys_sphere_integral G r)%:E] /\
  is_measure_integral (measure_restrict L1 J)
    (real_total_integrand (hsys_sphere_integral G)) a%:E.
Proof.
move=> hn hG.
pose g1 := fun x : X => if `[< U x >] then G x else 0.
have hg1 : is_measure_integral Leb (real_total_integrand g1) a%:E.
  apply: (measure_integral_graph_equivalent (hsys_zero_extension_total U G)).
  exact: (restricted_integral_zero_extension_iff hLm _ _
    (hsys_ball_lebesgue_measurable 1)).1 hG.
have [b [hb hP]] := polar_sphere_integral_formula hn (ex_intro _ _ hg1).
rewrite (measure_integral_unique hb hg1) in hP.
pose P := radial_sphere_integral (real_total_integrand g1).
pose P0 := partial_function_zero_extension (0 : extended_real_line R)
  [set r : R | 0 < r] P.
have hP0 : is_measure_integral L1 P0 a%:E := hP.
have hfin := measure_summable_finite_almost hL1 (ex_intro _ a hP0).
(* the inner integral of g1 over ∂U(0, r), for r ∈ J *)
have hin (r : R) (y : \bar R) : J r -> partial_function_graph P0 r y ->
    y \is a fin_num ->
    is_measure_integral (measure_restrict HM (hsys_sphere r))
      (real_total_integrand G) (hsys_sphere_integral G r)%:E /\
    y = (hsys_sphere_integral G r)%:E.
  move=> /andP[hr0 hr1] hy hy'.
  have hPy : partial_function_graph P r y.
    move: hy; rewrite /P0 partial_function_zero_extension_graph.
    by case=> [[_ h]|[hnr _]] //; exfalso; exact: hnr.
  have hS := (radial_sphere_integral_graph _ _ _).1 hPy.
  have hS' : is_measure_subset_integral HM (hsys_sphere r)
      (real_total_integrand G) y.
    apply: (measure_integral_graph_equivalent _ hS) => x z.
    rewrite !partial_function_zero_extension_graph.
    split=> -[[hx hz]|[hx ->]]; [left|right|left|right]; split=> //.
    - move: hz; rewrite /g1 !real_total_integrand_graph.
      case: asboolP => // hU.
      by exfalso; exact: hU (hsys_sphere_in_ball hr1 hx).
    - move: hz; rewrite /g1 !real_total_integrand_graph.
      case: asboolP => // hU.
      by exfalso; exact: hU (hsys_sphere_in_ball hr1 hx).
  have hR := (restricted_integral_zero_extension_iff hHm _ _
    (hsys_sphere_hausdorff_measurable r)).2 hS'.
  have [c ec] : exists c : R, y = c%:E.
    by move: hy'; case: y {hy hPy hS hS' hR} => // c _; exists c.
  rewrite ec in hR; rewrite ec (hsys_sphere_integral_value hR); split=> //.
have hJ : measure_almost_everywhere_on L1 J [set r |
    is_measure_integral (measure_restrict HM (hsys_sphere r))
      (real_total_integrand G) (hsys_sphere_integral G r)%:E].
  apply: (measure_null_subset hL1 _ hfin) => r [hr hnot] [y [hy hy']].
  by apply: hnot; exact: (hin r y hr hy hy').1.
split=> //.
apply: (restricted_integral_zero_extension_iff hL1 _ _
  hsys_interval_J_measurable).2.
apply: (measure_integral_almost_equal hL1 hP0).
rewrite /measure_almost_equal /measure_almost_everywhere.
apply: (measure_null_subset hL1 (B := ~` partial_extended_finite_locus P0
  `|` [set 1])); last first.
  by apply: measure_null_union => //; exact: lebesgue_scalar_singleton.
move=> r hr; case: (pselect (r = 1)) => [->|hr1]; first by right.
left => -[y [hy hy']]; apply: hr.
have [hr0|hr0] := lerP r 0.
  have hn0 : ~ (0 < r) by move=> h; have := lt_le_trans h hr0; rewrite ltxx.
  have hnJ : ~ J r by move=> /andP[h _].
  exists 0; split.
    by apply/partial_function_zero_extension_graph; right.
  by apply/partial_function_zero_extension_graph; right.
have [hr1'|hr1'] := ltrP r 1.
  have hJr : J r by apply/andP.
  have [_ ey] := hin r y hJr hy hy'.
  exists y; split=> //.
  apply/partial_function_zero_extension_graph; left; split=> //.
  by apply/real_total_integrand_graph; rewrite ey.
have hr1'' : 1 < r by rewrite lt_neqAle eq_sym hr1' andbT; apply/eqP.
(* for r > 1, the sphere ∂U(0, r) does not meet U *)
exists 0; split.
  apply/partial_function_zero_extension_graph; left; split=> //.
  apply/radial_sphere_integral_graph.
  apply: (measure_integral_graph_equivalent _ (hsys_zero_integral hHm)).
  move=> x z; rewrite partial_function_zero_extension_graph
    real_total_integrand_graph.
  split=> [<-|[[hx hz]|[_ ->]]] //.
    case: (pselect (hsys_sphere r x)) => hx; [left|right]; split=> //.
    rewrite /g1 real_total_integrand_graph; case: asboolP => // hU.
    by exfalso; exact: hsys_sphere_off_ball hr1'' hx hU.
  move: hz; rewrite /g1 real_total_integrand_graph; case: asboolP => // hU.
  by exfalso; exact: hsys_sphere_off_ball hr1'' hx hU.
have hnJ : ~ J r.
  by move=> /andP[_ h]; have := lt_le_trans h hr1'; rewrite ltxx.
by apply/partial_function_zero_extension_graph; right.
Qed.

End SpherePolar.
