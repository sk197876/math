(** Allard (1972), 3.3, printed p. 430; blueprint al:3.3, for M = U = R^n.
    For a varifold V on R^n, x ∈ R^n and β ∈ K(G(n, k)),

        V^{(x)}(β) = lim_{r → 0+} ∫_{B(x, r) × G(n, k)} β(S) dV(y, S)
                                   / ‖V‖ B(x, r)

    ([varifold_disintegration]). For ‖V‖ almost all x the limit exists for
    every β and V^{(x)} is a Radon probability measure on G(n, k); the
    function [x ↦ V^{(x)}(β)] is ‖V‖ measurable; and
    ∫ α dV = ∫ V^{(x)}(α_x) d‖V‖ x for α ∈ K(R^n × G(n, k)) ([allard_3_3]).
    The support condition of al:3.3 is void for M = R^n. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  cardinality functions reals constructive_ereal topology normedtype lra.
From Federer Require Import EuclideanInnerProduct InnerMetric MeasureUP
  MeasurePushforward MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP
  RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel BorelFunctionUP
  BorelFunctionBasic CharacteristicFunctionUP CharacteristicBorel
  MeasureFiniteCharacteristicIntegral MeasureDensity MeasureDensityCover
  BoundedRealDensityMeasure RadonProperPushforward MeasurableFunctionUP
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  RealFiniteDensityIntegral MeasureIntegralComparison MeasureIntegralUniqueness
  MeasureIntegralAlmostEquality MeasureStepIntegralIdentification
  MeasurableAlmostModification MeasurableTotalBasic
  RealTotalMeasurabilityProjection TopologicalProductMaps
  CompactSupportFunctionUP CompactSupportUniformBound
  CompactSupportFunctionLattice RealMetricBackground MetricClosedBalls
  EuclideanClosedBallCompact FunctionLatticeUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardCountableDense AllardRectifiabilityCriterion AllardWeightDerivative.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section Background.
Variable R : realType.

(** Source for [allard_affine_continuous]: [z ↦ a u(z) + b] is continuous
    whenever u is. Supporting lemma. *)
Lemma allard_affine_continuous (X : topologicalType) (u : X -> R) (a b : R) :
  continuous (u : X -> real_line_metric R) ->
  continuous ((fun z => a * u z + b) : X -> real_line_metric R).
Proof.
move=> hu z.
apply: (@continuousD R R^o X (fun z => a * u z) (fun _ => b) z);
  last exact: cvg_cst.
by apply: (@continuousM R X (fun _ => a) u z); [exact: cvg_cst|exact: hu].
Qed.

(** Source for [allard_scale_continuous]: [z ↦ a u(z)] is continuous
    whenever u is. Supporting lemma. *)
Lemma allard_scale_continuous (X : topologicalType) (u : X -> R) (a : R) :
  continuous (u : X -> real_line_metric R) ->
  continuous ((fun z => a * u z) : X -> real_line_metric R).
Proof.
move=> hu z.
by apply: (@continuousM R X (fun _ => a) u z); [exact: cvg_cst|exact: hu].
Qed.

(** Source for [allard_near_limit]: a function which agrees with f for
    r > 0 has the same limit as f as r → 0+. Supporting lemma. *)
Lemma allard_near_limit (f g : R -> R) (L : R) :
  f r @[r --> 0^'+] --> L -> (forall r, 0 < r -> g r = f r) ->
  g r @[r --> 0^'+] --> L.
Proof.
move=> hf hg.
have he : \forall r \near 0^'+, f r = g r.
  by near=> r; rewrite hg //; near: r; exact: nbhs_right_gt.
exact: (cvg_trans (near_eq_cvg he) hf).
Unshelve. all: by end_near.
Qed.

(** Source for [allard_radius_small]: for e > 0 there is a natural number i
    with 1/(i + 1) ≤ e. Supporting lemma. *)
Lemma allard_radius_small (e : R) : 0 < e -> exists i : nat, i.+1%:R^-1 <= e.
Proof. exact: allard_tent_radius_small. Qed.

End Background.

Section Disintegration.
Variable R : realType.
Variables n k : nat.
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation RnM := (inner_metric_space hBn).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation KA := (@compactly_supported_continuous_functions R GA).
Local Notation KB := (@compactly_supported_continuous_functions R GB).
Local Notation cb x r := (metric_closed_ball (x : RnM) r).
Local Notation cball j := (metric_closed_ball (0 : RnM) j%:R).
Local Notation pi := (@grassmann_bundle_point R n k).

(** Source for [varifold_ball_integral]: Allard 3.3, p. 430: the integral
    ∫_{B(x, r) × G(n, k)} w dV, as the value of radon_value on the function
    equal to w over B(x, r) and to 0 elsewhere. Definition. *)
Definition varifold_ball_integral (V : set GB -> \bar R) (x : RnM) (r : R)
    (w : GB -> R) : R :=
  radon_value V (fun z : GB => if `[< cb x r z.1 >] then w z else 0).

(** Source for [varifold_quotient]: Allard 3.3, p. 430: the quotient
    ∫_{B(x, r) × G(n, k)} β(S) dV(y, S) / ‖V‖ B(x, r). Definition. *)
Definition varifold_quotient (V : set GB -> \bar R) (x : RnM) (beta : GA -> R)
    (r : R) : R :=
  varifold_ball_integral V x r (fun z : GB => beta z.2) /
    fine (varifold_weight V (cb x r)).

(** Source for [varifold_disintegration]: Allard 3.3, p. 430: V^{(x)}(β),
    the limit of the quotient as r → 0+; it is meaningful where the limit
    exists. Definition. *)
Definition varifold_disintegration (V : set GB -> \bar R) (x : RnM)
    (beta : GA -> R) : R :=
  lim (varifold_quotient V x beta r @[r --> 0^'+]).

Variable V : set GB -> \bar R.
Hypothesis hV : is_varifold V.
Local Notation W := (varifold_weight V).
Local Notation vbi := (varifold_ball_integral V).
Local Notation rho w := (measure_with_density V (real_total_integrand w)).
Local Notation nuw w := (measure_pushforward pi (rho w)).

Let hVm : is_measure V := varifold_measure hV.
Let hVr : is_radon_measure V := varifold_radon hV.
Let hVb : is_borel_regular_measure V := radon_borel_regular hVm hVr.
Let hWm : is_measure W := (allard_3_1 hV).1.
Let hWr : is_radon_measure W := (allard_3_1 hV).2.
Let hWb : is_borel_regular_measure W := radon_borel_regular hWm hWr.
Let hWfin (C : set RnM) : compact C -> (W C < +oo)%E.
Proof. exact: radon_compact_finite hWr C. Qed.

(** Source for [allard_ball_weight_finite]: ‖V‖ B(x, r) is finite, since
    ‖V‖ is a Radon measure (Allard 3.1). Supporting lemma. *)
Lemma allard_ball_weight_finite (x : RnM) (r : R) : W (cb x r) \is a fin_num.
Proof.
rewrite ge0_fin_numE ?(measure_nonnegative hWm) //.
exact: hWfin (@euclidean_closed_metric_ball_compact R n x r).
Qed.

(** Source for [allard_preimage_borel]: π^{-1}[A] is a Borel set for every
    Borel set A ⊆ R^n, since π is continuous. Supporting lemma. *)
Lemma allard_preimage_borel (A : set RnM) :
  borel_set A -> borel_set (pi @^-1` A).
Proof.
move=> hA.
exact: (borel_function_preimage
  (continuous_borel_function (@grassmann_bundle_point_continuous R n k)) hA).
Qed.

(** Source for [allard_weight_density_facts]: Federer 2.4.10, p. 85, and
    2.2.17, p. 72: for continuous w with 0 ≤ w ≤ 1, V ⌞ w is a Radon measure
    over G_k(R^n), and nu_w = π_# (V ⌞ w) is a Borel regular measure over
    R^n with nu_w ≤ ‖V‖; this is the measure nu_β of the proof of Allard
    3.3 for w(y, S) = β(S). Supporting lemma. *)
Lemma allard_weight_density_facts (w : GB -> R) :
  continuous (w : GB -> real_line_metric R) -> (forall z, 0 <= w z <= 1) ->
  [/\ is_measure (rho w), is_radon_measure (rho w), is_measure (nuw w),
    is_borel_regular_measure (nuw w) & forall A, (nuw w A <= W A)%E].
Proof.
move=> hw hw01.
have hk : is_measure_measurable_function V (real_total_integrand w).
  exact: varifold_borel_measurable hV (continuous_borel_function hw).
have hrm : is_measure (rho w).
  apply: (measure_density_is_measure hVm
    (measure_with_density_laws V (real_total_integrand w))).
  exact: (unit_real_density_measure_nonnegative hVm hw01).
pose C (j : nat) := pi @^-1` cball j.
pose O (j : nat) := pi @^-1` [set y : RnM | mdist (0 : RnM) y < j%:R].
have hrr : is_radon_measure (rho w).
  apply: (unit_real_density_measure_radon hVm hVr hk hw01 (C := C) (W := O)).
  - move=> j; apply: grassmann_bundle_point_proper.
    exact: (@euclidean_closed_metric_ball_compact R n 0 _).
  - move=> j; apply: open_comp; last exact: metric_open_ball_open.
    by move=> z _; exact: grassmann_bundle_point_continuous.
  - by move=> j z hz; rewrite /C /preimage /= /metric_closed_ball; exact: ltW.
  - move=> z _; exists (Num.bound (mdist (0 : RnM) z.1))=> //.
    exact/ltW/(archi_boundP (mdist_ge0 _ _)).
  - move=> z _; exists (Num.bound (mdist (0 : RnM) z.1))=> //.
    exact: (archi_boundP (mdist_ge0 _ _)).
have hnm : is_measure (nuw w) := measure_pushforward_is_measure pi hrm.
have hnr : is_radon_measure (nuw w).
  exact: (proper_continuous_radon_pushforward hrm hrr
    (@euclidean_metric_hausdorff R n) (@euclidean_metric_locally_compact R n)
    (@grassmann_bundle_point_continuous R n k)
    (@grassmann_bundle_point_proper R n k)).
split=> //; first exact: radon_borel_regular hnm hnr.
move=> A; exact: (unit_real_density_measure_bound hVm hVr hw01 (pi @^-1` A)).
Qed.

(** Source for [allard_weight_cut_integral]: Federer 2.4.10, p. 85: for
    continuous w with 0 ≤ w ≤ 1 and a Borel set A ⊆ R^n,
    nu_w(A) = ∫_{π^{-1}[A]} w dV. Supporting lemma. *)
Lemma allard_weight_cut_integral (w : GB -> R) (A : set RnM) :
  continuous (w : GB -> real_line_metric R) -> (forall z, 0 <= w z <= 1) ->
  borel_set A ->
  is_measure_integral V
    (real_total_integrand (fun z : GB => if `[< A z.1 >] then w z else 0))
    (nuw w A).
Proof.
move=> hw hw01 hA.
have [hrm hrr _ _ _] := allard_weight_density_facts hw hw01.
have hk : is_measure_measurable_function V (real_total_integrand w).
  exact: varifold_borel_measurable hV (continuous_borel_function hw).
have hAb := allard_preimage_borel hA.
pose s (z : GB) : real_line_metric R := if `[< A z.1 >] then 1 else 0.
have hs : is_characteristic_function (pi @^-1` A) s.
  split=> z hz; rewrite /s; first by rewrite asboolT.
  by rewrite asboolF.
have hsm : measure_measurable (rho w) (pi @^-1` A).
  exact: (borel_regular_borel_measurable hrm (radon_borel_regular hrm hrr) hAb).
have h1 := measure_positive_characteristic_integral hrm hs hsm ltr01.
have e1 : (fun z => 1 * s z) = s by apply: funext=> z; rewrite mul1r.
rewrite e1 mul1e in h1.
have hsb : is_borel_function s := (characteristic_function_borel_iff hs).1 hAb.
have hsV : is_measure_measurable_function V (real_total_integrand s).
  exact: varifold_borel_measurable hV hsb.
have h2 := (real_finite_density_integral_iff hVm (measure_with_density_laws V _)
  hk (unit_real_density_measure_nonnegative hVm hw01) hsV _).1 h1.
have e2 : (fun z => s z * w z) =
  (fun z : GB => if `[< A z.1 >] then w z else 0).
  by apply: funext=> z; rewrite /s; case: asboolP=> _; rewrite ?mul1r ?mul0r.
by rewrite e2 in h2.
Qed.

(** Source for [allard_weight_ball_integral]: for continuous w with
    0 ≤ w ≤ 1, ∫_{B(x, r) × G(n, k)} w dV = nu_w B(x, r), a real number.
    Supporting lemma. *)
Lemma allard_weight_ball_integral (w : GB -> R) (x : RnM) (r : R) :
  continuous (w : GB -> real_line_metric R) -> (forall z, 0 <= w z <= 1) ->
  nuw w (cb x r) = (vbi x r w)%:E.
Proof.
move=> hw hw01.
have [_ _ hnm _ hle] := allard_weight_density_facts hw hw01.
have hf : nuw w (cb x r) \is a fin_num.
  rewrite ge0_fin_numE ?(measure_nonnegative hnm) //.
  apply: le_lt_trans (hle _) _.
  exact: hWfin (@euclidean_closed_metric_ball_compact R n x r).
have h := allard_weight_cut_integral hw hw01
  (closed_borel_set (@metric_closed_ball_closed R RnM x r)).
rewrite -(fineK hf) in h *.
by rewrite /varifold_ball_integral (radon_valueP h).
Qed.

(** Source for [allard_ball_characteristic_integral]: Federer 2.4.2,
    p. 80, and Allard 3.1, p. 429: ∫_{B(x, r) × G(n, k)} 1 dV = ‖V‖ B(x, r).
    Supporting lemma. *)
Lemma allard_ball_characteristic_integral (x : RnM) (r : R) :
  is_measure_integral V
    (real_total_integrand (fun z : GB => if `[< cb x r z.1 >] then 1 else 0))
    (W (cb x r)).
Proof.
pose s (z : GB) : real_line_metric R := if `[< cb x r z.1 >] then 1 else 0.
have hs : is_characteristic_function (pi @^-1` cb x r) s.
  split=> z hz; rewrite /s; first by rewrite asboolT.
  by rewrite asboolF.
have hsm : measure_measurable V (pi @^-1` cb x r).
  apply: (borel_regular_borel_measurable hVm hVb).
  exact: allard_preimage_borel
    (closed_borel_set (@metric_closed_ball_closed R RnM x r)).
have h1 := measure_positive_characteristic_integral hVm hs hsm ltr01.
have e1 : (fun z => 1 * s z) = s by apply: funext=> z; rewrite mul1r.
by rewrite e1 mul1e in h1.
Qed.

(** Source for [allard_ball_integral_one]: ∫_{B(x, r) × G(n, k)} 1 dV is
    the real number ‖V‖ B(x, r). Supporting lemma. *)
Lemma allard_ball_integral_one (x : RnM) (r : R) :
  vbi x r (fun _ => 1) = fine (W (cb x r)).
Proof.
have h := allard_ball_characteristic_integral x r.
rewrite -(fineK (allard_ball_weight_finite x r)) in h.
exact: radon_valueP h.
Qed.

(** Source for [allard_ball_integral_exists]: for continuous bounded u,
    the integral ∫_{B(x, r) × G(n, k)} u dV exists and is finite; u is an
    affine combination of a continuous function with values in [0, 1] and
    the constant 1 (Federer 2.4.4). Supporting lemma. *)
Lemma allard_ball_integral_exists (u : GB -> R) (c : R) (x : RnM) (r : R) :
  continuous (u : GB -> real_line_metric R) -> (forall z, `|u z| <= c) ->
  is_measure_integral V
    (real_total_integrand (fun z : GB => if `[< cb x r z.1 >] then u z else 0))
    (vbi x r u)%:E.
Proof.
move=> hu hc.
pose c' := `|c| + 1.
have hc' : 0 < c' by rewrite /c' ltr_wpDl.
have h2c : 0 < 2 * c' by rewrite mulr_gt0.
pose w (z : GB) := (u z + c') / (2 * c').
have hw : continuous (w : GB -> real_line_metric R).
  have e : w = (fun z => (2 * c')^-1 * u z + c' / (2 * c')).
    by apply: funext=> z; rewrite /w mulrDl mulrC.
  rewrite e; exact: allard_affine_continuous hu.
have hw01 z : 0 <= w z <= 1.
  have := hc z; rewrite ler_norml=> /andP [hl hh].
  have hcc : c <= `|c| := ler_norm c.
  rewrite /w ler_pdivrMr // mul1r divr_ge0 ?(ltW h2c) //=; rewrite /c'; lra.
have h1 := allard_weight_cut_integral hw hw01
  (closed_borel_set (@metric_closed_ball_closed R RnM x r)).
rewrite allard_weight_ball_integral // in h1.
have h0 := allard_ball_characteristic_integral x r.
rewrite -(fineK (allard_ball_weight_finite x r)) in h0.
have h3 := real_total_integral_add hVm
  (real_total_integral_scale hVm (2 * c') h1)
  (real_total_integral_scale hVm (- c') h0).
have e : (fun z : GB => 2 * c' * (if `[< cb x r z.1 >] then w z else 0) +
    - c' * (if `[< cb x r z.1 >] then 1 else 0)) =
    (fun z : GB => if `[< cb x r z.1 >] then u z else 0).
  apply: funext=> z; case: asboolP=> _; last by rewrite !mulr0 addr0.
  by rewrite /w mulr1 mulrC divfK ?gt_eqF // addrK.
rewrite e in h3.
by rewrite /varifold_ball_integral (radon_valueP h3).
Qed.

(** Source for [allard_ball_integral_add]: additivity of
    [u ↦ ∫_{B(x, r) × G(n, k)} u dV] on continuous bounded functions,
    Federer 2.4.4. Supporting lemma. *)
Lemma allard_ball_integral_add (u v : GB -> R) (cu cv : R) (x : RnM) (r : R) :
  continuous (u : GB -> real_line_metric R) -> (forall z, `|u z| <= cu) ->
  continuous (v : GB -> real_line_metric R) -> (forall z, `|v z| <= cv) ->
  vbi x r (fun z => u z + v z) = vbi x r u + vbi x r v.
Proof.
move=> hu hcu hv hcv.
have h := real_total_integral_add hVm (allard_ball_integral_exists x r hu hcu)
  (allard_ball_integral_exists x r hv hcv).
have e : (fun z : GB => (if `[< cb x r z.1 >] then u z else 0) +
    (if `[< cb x r z.1 >] then v z else 0)) =
    (fun z : GB => if `[< cb x r z.1 >] then u z + v z else 0).
  by apply: funext=> z; case: asboolP=> _; rewrite ?addr0.
rewrite e in h.
by rewrite /varifold_ball_integral (radon_valueP h).
Qed.

(** Source for [allard_ball_integral_scale]: homogeneity of
    [u ↦ ∫_{B(x, r) × G(n, k)} u dV] on continuous bounded functions,
    Federer 2.4.4. Supporting lemma. *)
Lemma allard_ball_integral_scale (u : GB -> R) (c a : R) (x : RnM) (r : R) :
  continuous (u : GB -> real_line_metric R) -> (forall z, `|u z| <= c) ->
  vbi x r (fun z => a * u z) = a * vbi x r u.
Proof.
move=> hu hc.
have h := real_total_integral_scale hVm a
  (allard_ball_integral_exists x r hu hc).
have e : (fun z : GB => a * (if `[< cb x r z.1 >] then u z else 0)) =
    (fun z : GB => if `[< cb x r z.1 >] then a * u z else 0).
  by apply: funext=> z; case: asboolP=> _; rewrite ?mulr0.
rewrite e in h.
by rewrite /varifold_ball_integral (radon_valueP h).
Qed.

(** Source for [allard_ball_integral_bound]: Federer 2.4.4: if u is
    continuous and bounded and |u| ≤ e on B(x, r) × G(n, k), then
    |∫_{B(x, r) × G(n, k)} u dV| ≤ e ‖V‖ B(x, r). Supporting lemma. *)
Lemma allard_ball_integral_bound (u : GB -> R) (c e : R) (x : RnM) (r : R) :
  continuous (u : GB -> real_line_metric R) -> (forall z, `|u z| <= c) ->
  (forall z : GB, cb x r z.1 -> `|u z| <= e) ->
  `|vbi x r u| <= e * fine (W (cb x r)).
Proof.
move=> hu hc he.
have hI := allard_ball_integral_exists x r hu hc.
have h0 := allard_ball_characteristic_integral x r.
rewrite -(fineK (allard_ball_weight_finite x r)) in h0.
have hp := real_total_integral_scale hVm e h0.
have hn := real_total_integral_scale hVm (- e) h0.
have hle (f g : GB -> R) a b :
    is_measure_integral V (real_total_integrand f) a%:E ->
    is_measure_integral V (real_total_integrand g) b%:E ->
    (forall z, f z <= g z) -> a <= b.
  move=> hf hg hfg; rewrite -lee_fin.
  apply: (measure_integral_monotone hVm hf hg).
  apply: (measure_almost_everywhere_mono hVm _
    (measure_almost_everywhere_true hVm))=> z _.
  exists (f z)%:E, (g z)%:E; split; first exact/real_total_integrand_graph.
  by split; [exact/real_total_integrand_graph|rewrite lee_fin].
rewrite ler_norml; apply/andP; split.
- rewrite -mulNr; apply: (hle _ _ _ _ hn hI)=> z.
  case: asboolP=> hz; last by rewrite mulr0.
  by rewrite mulr1 lerNl; apply: le_trans (he z hz); rewrite -normrN ler_norm.
- apply: (hle _ _ _ _ hI hp)=> z.
  case: asboolP=> hz; last by rewrite mulr0.
  by rewrite mulr1; apply: le_trans (he z hz); exact: ler_norm.
Qed.

(** Source for [allard_ball_integral_sub]: [u ↦ ∫_{B(x, r) × G(n, k)} u dV]
    preserves differences of continuous bounded functions, Federer 2.4.4.
    Supporting lemma. *)
Lemma allard_ball_integral_sub (u v : GB -> R) (cu cv : R) (x : RnM) (r : R) :
  continuous (u : GB -> real_line_metric R) -> (forall z, `|u z| <= cu) ->
  continuous (v : GB -> real_line_metric R) -> (forall z, `|v z| <= cv) ->
  vbi x r (fun z => u z - v z) = vbi x r u - vbi x r v.
Proof.
move=> hu hcu hv hcv.
have hv'' := allard_scale_continuous (a := -1) hv.
have hcv' z : `|-1 * v z| <= cv by rewrite mulN1r normrN.
have e : (fun z => u z - v z) = (fun z => u z + -1 * v z).
  by apply: funext=> z; rewrite mulN1r.
rewrite e (allard_ball_integral_add x r hu hcu hv'' hcv').
by rewrite (allard_ball_integral_scale (-1) x r hv hcv) mulN1r.
Qed.

(** Source for [allard_ball_integral_ge0]: Federer 2.4.4: the integral of
    a nonnegative continuous bounded function over B(x, r) × G(n, k) is
    nonnegative. Supporting lemma. *)
Lemma allard_ball_integral_ge0 (u : GB -> R) (c : R) (x : RnM) (r : R) :
  continuous (u : GB -> real_line_metric R) -> (forall z, `|u z| <= c) ->
  (forall z, 0 <= u z) -> 0 <= vbi x r u.
Proof.
move=> hu hc hpos.
have hI := allard_ball_integral_exists x r hu hc.
have h0 := radon_value_integral hVm hVr
  (@compactly_supported_zero_function R GB).
rewrite radon_value_zero // in h0.
rewrite -lee_fin; apply: (measure_integral_monotone hVm h0 hI).
apply: (measure_almost_everywhere_mono hVm _
  (measure_almost_everywhere_true hVm))=> z _.
exists 0%:E, (if `[< cb x r z.1 >] then u z else 0)%:E.
split; first exact/real_total_integrand_graph.
split; first exact/real_total_integrand_graph.
by rewrite lee_fin; case: asboolP.
Qed.

(** Source for [allard_lift_continuous]: [(y, S) ↦ β(S)] is continuous on
    G_k(R^n) = R^n × G(n, k) whenever β is continuous. Supporting lemma. *)
Lemma allard_lift_continuous (beta : GA -> R) :
  continuous (beta : GA -> real_line_metric R) ->
  continuous ((fun z : GB => beta z.2) : GB -> real_line_metric R).
Proof.
move=> hb.
have hs : continuous ((fun z : GB => z.2) : GB -> GA) :=
  @second_projection_continuous RnM GA.
by move=> z; apply: (continuous_comp (hs z)); exact: hb.
Qed.

(** Source for [allard_KA_continuous]: every continuous real function on
    the compact space G(n, k) belongs to K(G(n, k)) (Allard 2.4,
    new:grass_compact). Supporting lemma. *)
Lemma allard_KA_continuous (beta : GA -> R) :
  continuous (beta : GA -> real_line_metric R) -> KA beta.
Proof.
move=> hb; split=> //.
apply: (real_function_compact_support_in_closed_set
  (@projection_grassmann_compact R n k) (@closedT GA)).
by move=> S /(_ I).
Qed.

(** Source for [allard_section_K]: for α ∈ K(R^n × G(n, k)) and x ∈ R^n,
    α_x = [S ↦ α(x, S)] belongs to K(G(n, k)); Allard 3.3, p. 430.
    Supporting lemma. *)
Lemma allard_section_K (w : GB -> R) (x : RnM) :
  KB w -> KA (fun S : GA => w ((x, S) : GB)).
Proof.
move=> [hw _]; apply: allard_KA_continuous=> S.
have hc : continuous (fun _ : GA => x) := @cst_continuous GA RnM x.
have hi : continuous (fun T : GA => T) by move=> T; exact: cvg_id.
have hp : continuous ((fun T : GA => (x, T)) : GA -> GB).
  have h := @topological_pair_continuous GA RnM GA (fun _ => x) (fun T => T)
    hc hi.
  exact: h.
by apply: (continuous_comp (hp S)); exact: hw.
Qed.

(** Source for [allard_unit_rescale]: a continuous function u with
    |u| ≤ c is 2 a w − a for some a > 0 and some continuous w with values in
    [0, 1]. Supporting lemma. *)
Lemma allard_unit_rescale (u : GB -> R) (c : R) :
  continuous (u : GB -> real_line_metric R) -> (forall z, `|u z| <= c) ->
  exists (w : GB -> R) (a : R), [/\ continuous (w : GB -> real_line_metric R),
    forall z, 0 <= w z <= 1, 0 < a & forall z, u z = 2 * a * w z - a].
Proof.
move=> hu hc.
pose a := `|c| + 1.
have ha : 0 < a by rewrite /a ltr_wpDl.
have h2a : 0 < 2 * a by rewrite mulr_gt0.
exists (fun z => (u z + a) / (2 * a)), a; split=> //.
- have e : (fun z => (u z + a) / (2 * a)) =
      (fun z => (2 * a)^-1 * u z + a / (2 * a)).
    by apply: funext=> z; rewrite mulrDl mulrC.
  rewrite e; exact: allard_affine_continuous hu.
- move=> z; have := hc z; rewrite ler_norml=> /andP [hl hh].
  have hcc : c <= `|c| := ler_norm c.
  rewrite ler_pdivrMr // mul1r divr_ge0 ?(ltW h2a) //=; rewrite /a; lra.
- by move=> z; rewrite mulrC divfK ?gt_eqF // addrK.
Qed.

(** Source for [allard_lift_bound]: a member β of K(G(n, k)) is bounded,
    and so is [(y, S) ↦ β(S)]. Supporting lemma. *)
Lemma allard_lift_bound (beta : GA -> R) :
  KA beta -> exists c, forall z : GB, `|beta z.2| <= c.
Proof.
move=> hb; have [c [_ hc]] := compact_support_uniform_bound hb.
by exists c=> z; exact: hc.
Qed.

(** Source for [allard_quotient_limit]: the first part of the proof of
    Allard 3.3, p. 430: for β ∈ K(G(n, k)) the quotient defining V^{(x)}(β)
    converges as r → 0+ for ‖V‖ almost all x, and [x ↦ V^{(x)}(β)] is ‖V‖
    measurable. For 0 ≤ β ≤ 1 this is Federer 2.9.2, 2.9.5–2.9.7 applied to
    nu_β ([allard_weight_derivative_limit]); general β is an affine
    combination of such a function and the constant 1. Supporting lemma. *)
Lemma allard_quotient_limit (beta : GA -> R) :
  KA beta ->
  measure_almost_everywhere W
    [set x | cvg (varifold_quotient V x beta r @[r --> 0^'+])] /\
  is_measure_measurable_function W
    (real_total_integrand (fun x => varifold_disintegration V x beta)).
Proof.
move=> hb.
have hbc := allard_lift_continuous hb.1.
have [c hc] := allard_lift_bound hb.
have [w [a [hw hw01 ha hu]]] := allard_unit_rescale hbc hc.
have [_ _ hnm hnb hle] := allard_weight_density_facts hw hw01.
have [hcv hms] := allard_weight_derivative_limit hWm hWb hWfin hnm hnb hle.
pose q x r := fine (nuw w (cb x r)) / fine (W (cb x r)).
have hcw z : `|w z| <= 1.
  by have /andP [h0 h1] := hw01 z; rewrite ger0_norm.
have hc1 z : `|(fun _ : GB => (1 : R)) z| <= 1 by rewrite normr1.
have hone : continuous ((fun _ : GB => (1 : R)) : GB -> real_line_metric R).
  by move=> z; exact: cvg_cst.
have hQ x r : (0 < W (cb x r))%E ->
    varifold_quotient V x beta r = 2 * a * q x r - a.
  move=> hpos.
  have hf : fine (W (cb x r)) != 0.
    by rewrite gt_eqF // fine_gt0 // hpos /= ltey_eq allard_ball_weight_finite.
  have e : (fun z : GB => beta z.2) =
      (fun z => 2 * a * w z + - a * (fun _ : GB => (1 : R)) z).
    by apply: funext=> z; rewrite hu mulr1.
  have hw2' := allard_scale_continuous (a := 2 * a) hw.
  have h2a : 0 < 2 * a by rewrite mulr_gt0.
  have hb2 z : `|2 * a * w z| <= 2 * a * 1.
    rewrite normrM (gtr0_norm h2a).
    by apply: ler_wpM2l; [exact: ltW h2a|exact: hcw].
  have ho2' := allard_scale_continuous (a := - a) hone.
  have hbo z : `|- a * (fun _ : GB => (1 : R)) z| <= a * 1.
    by rewrite normrM normrN normr1 (gtr0_norm ha).
  rewrite /varifold_quotient e (allard_ball_integral_add x r hw2' hb2 ho2' hbo).
  rewrite (allard_ball_integral_scale (2 * a) x r hw hcw).
  rewrite (allard_ball_integral_scale (- a) x r hone hc1).
  rewrite allard_ball_integral_one /q.
  rewrite (allard_weight_ball_integral x r hw hw01) /=.
  by rewrite mulrDl mulfK // mulrA.
have hP := measure_almost_everywhere_and hWm
  (allard_weight_positive_balls hWm hWb hWfin) hcv.
have hlim x : (forall r, 0 < r -> (0 < W (cb x r))%E) ->
    cvg (q x r @[r --> 0^'+]) ->
    varifold_quotient V x beta r @[r --> 0^'+] -->
      2 * a * lim (q x r @[r --> 0^'+]) - a.
  move=> hpos hqx.
  have hc2 : (fun r => 2 * a * q x r - a) r @[r --> 0^'+] -->
      2 * a * lim (q x r @[r --> 0^'+]) - a.
    apply: (@cvgB _ R^o); last exact: cvg_cst.
    by apply: cvgM; [exact: cvg_cst|exact: hqx].
  by apply: (allard_near_limit hc2)=> r hr; exact: hQ x r (hpos r hr).
split.
  apply: (measure_almost_everywhere_mono hWm _ hP)=> x [hpos hqx].
  by apply/cvg_ex; eexists; exact: hlim.
have hF : is_measure_measurable_function W (real_total_integrand
    (fun x => 2 * a * lim (q x r @[r --> 0^'+]) + - a)).
  apply: (measurable_partial_real_embedding hWm).
  have hg : continuous ((fun t => 2 * a * t + - a) :
      real_line_metric R -> real_line_metric R).
    have hid : continuous ((fun t => t) :
        real_line_metric R -> real_line_metric R) by move=> t; exact: cvg_id.
    exact: (allard_affine_continuous (a := 2 * a) (b := - a) hid).
  exact: (measurable_total_borel_postcomposition hWm
    (real_total_measurability_projection hWm hms)
      (continuous_borel_function hg)).
apply: (measurable_function_almost_equal hWm hF).
apply: (measure_almost_everywhere_mono hWm _ hP)=> x [hpos hqx].
exists (2 * a * lim (q x r @[r --> 0^'+]) + - a)%:E.
split; first exact/real_total_integrand_graph.
apply/real_total_integrand_graph; congr EFin.
rewrite /varifold_disintegration; apply: cvg_lim; first exact: Rhausdorff.
exact: hlim.
Qed.

(** Source for [allard_quotient_difference]: Allard 3.3, p. 430:
    |nu_β B(x, r) − nu_γ B(x, r)| ≤ sup |β − γ| ‖V‖ B(x, r), so the
    quotients for β and γ differ by at most sup |β − γ|. Supporting
    lemma. *)
Lemma allard_quotient_difference (x : RnM) (beta gamma : GA -> R) (e r : R) :
  KA beta -> KA gamma -> (forall S, `|beta S - gamma S| <= e) ->
  (0 < W (cb x r))%E ->
  `|varifold_quotient V x beta r - varifold_quotient V x gamma r| <= e.
Proof.
move=> hb hg he hpos.
have hbc := allard_lift_continuous hb.1.
have hgc := allard_lift_continuous hg.1.
have hdc := allard_lift_continuous (allard_K_sub hb hg).1.
have [cb' hcb] := allard_lift_bound hb.
have [cg hcg] := allard_lift_bound hg.
have hf : 0 < fine (W (cb x r)).
  by rewrite fine_gt0 // hpos /= ltey_eq allard_ball_weight_finite.
rewrite /varifold_quotient -mulrBl.
rewrite -(allard_ball_integral_sub x r hbc hcb hgc hcg).
rewrite normrM normfV (gtr0_norm hf) ler_pdivrMr //.
by apply: (allard_ball_integral_bound (c := e) hdc)=> z; rewrite ?he.
Qed.

(** Source for [allard_disintegration_cvg]: Allard 3.3, p. 430: there is a
    set Z with ‖V‖(R^n ~ Z) = 0 such that, for x ∈ Z, ‖V‖ B(x, r) > 0 for
    r > 0 and the limit V^{(x)}(β) exists for every β ∈ K(G(n, k)). Z is
    the set where the limits exist for a countable dense subset of
    K(G(n, k)) (new:countable_dense); the quotients for other β form a
    Cauchy family by [allard_quotient_difference]. Supporting lemma. *)
Lemma allard_disintegration_cvg :
  exists Z : set RnM, measure_almost_everywhere W Z /\
    forall x, Z x -> (forall r, 0 < r -> (0 < W (cb x r))%E) /\
      forall beta, KA beta ->
        cvg (varifold_quotient V x beta r @[r --> 0^'+]).
Proof.
have [Qd [hQc hQd]] := projection_grassmann_separable R n k.
have [l [D [hDc hDK _ hl01 happ]]] := new_countable_dense hQc hQd
  (@projection_grassmann_locally_compact R n k).
pose Z := [set x | forall r, 0 < r -> (0 < W (cb x r))%E] `&`
  \bigcap_(g in D) [set x | cvg (varifold_quotient V x g r @[r --> 0^'+])].
exists Z; split.
  apply: (measure_almost_everywhere_and hWm
    (allard_weight_positive_balls hWm hWb hWfin)).
  apply: (measure_almost_everywhere_countable hWm hDc)=> g hg.
  exact: (allard_quotient_limit (hDK g hg)).1.
move=> x [hpos hD]; split=> // beta hb.
apply: cauchy_cvg; apply: cauchy_exP=> e he.
have he2 : 0 < e / 2 by rewrite divr_gt0.
have [i hi] := allard_radius_small he2.
have [j [g [hgD hg]]] := happ beta hb.
have hgK := hDK _ (hgD i).
have hcg : cvg (varifold_quotient V x (g i) r @[r --> 0^'+]) := hD _ (hgD i).
exists (lim (varifold_quotient V x (g i) r @[r --> 0^'+])).
move/(@cvgrPdist_lt _ R^o): hcg=> /(_ (e / 2) he2) hnear.
have hdiff S : `|beta S - g i S| <= e / 2.
  apply: le_trans (hg i S) _; apply: le_trans hi.
  have /andP [h0 h1] := hl01 j S.
  by rewrite ler_piMr // invr_ge0 ler0n.
suff h : \forall r \near 0^'+, ball
    (lim (varifold_quotient V x (g i) r @[r --> 0^'+])) e
    (varifold_quotient V x beta r) by exact: h.
near=> r.
have hr : 0 < r by near: r; exact: nbhs_right_gt.
have h1 : `|lim (varifold_quotient V x (g i) r @[r --> 0^'+]) -
    varifold_quotient V x (g i) r| < e / 2 by near: r; exact: hnear.
have h2 := allard_quotient_difference hb hgK hdiff (hpos r hr).
rewrite /ball /=; move: h1 h2; rewrite !ltr_norml !ler_norml.
by move=> /andP [h1 h1'] /andP [h2 h2']; apply/andP; split; lra.
Unshelve. all: by end_near.
Qed.

(** Source for [allard_disintegration_add]: Allard 3.3, p. 430: V^{(x)} is
    additive on K(G(n, k)) where the limits exist. Supporting lemma. *)
Lemma allard_disintegration_add (x : RnM) (beta gamma : GA -> R) :
  KA beta -> KA gamma ->
  cvg (varifold_quotient V x beta r @[r --> 0^'+]) ->
  cvg (varifold_quotient V x gamma r @[r --> 0^'+]) ->
  varifold_disintegration V x (fun S => beta S + gamma S) =
    varifold_disintegration V x beta + varifold_disintegration V x gamma.
Proof.
move=> hb hg hcb hcg.
have [cb' hcb'] := allard_lift_bound hb.
have [cg hcg'] := allard_lift_bound hg.
have hs : (fun r => varifold_quotient V x beta r +
    varifold_quotient V x gamma r) r @[r --> 0^'+] -->
    varifold_disintegration V x beta + varifold_disintegration V x gamma.
  by apply: (@cvgD _ R^o); [exact: hcb|exact: hcg].
apply: cvg_lim; first exact: Rhausdorff.
apply: (allard_near_limit hs)=> r _.
rewrite /varifold_quotient -mulrDl.
by rewrite -(allard_ball_integral_add x r (allard_lift_continuous hb.1) hcb'
  (allard_lift_continuous hg.1) hcg').
Qed.

(** Source for [allard_disintegration_scale]: Allard 3.3, p. 430: V^{(x)} is
    homogeneous on K(G(n, k)) where the limits exist. Supporting lemma. *)
Lemma allard_disintegration_scale (x : RnM) (c : R) (beta : GA -> R) :
  KA beta -> cvg (varifold_quotient V x beta r @[r --> 0^'+]) ->
  varifold_disintegration V x (fun S => c * beta S) =
    c * varifold_disintegration V x beta.
Proof.
move=> hb hcb.
have [cb' hcb'] := allard_lift_bound hb.
have hs : (fun r => c * varifold_quotient V x beta r) r @[r --> 0^'+] -->
    c * varifold_disintegration V x beta.
  by apply: cvgM; [exact: cvg_cst|exact: hcb].
apply: cvg_lim; first exact: Rhausdorff.
apply: (allard_near_limit hs)=> r _.
rewrite /varifold_quotient mulrA.
by rewrite -(allard_ball_integral_scale c x r
  (allard_lift_continuous hb.1) hcb').
Qed.

(** Source for [allard_disintegration_ge0]: Allard 3.3, p. 430: V^{(x)} is
    nonnegative on nonnegative members of K(G(n, k)) where the limits
    exist. Supporting lemma. *)
Lemma allard_disintegration_ge0 (x : RnM) (beta : GA -> R) :
  KA beta -> cvg (varifold_quotient V x beta r @[r --> 0^'+]) ->
  (forall S, 0 <= beta S) -> 0 <= varifold_disintegration V x beta.
Proof.
move=> hb hcb hpos.
have [cb' hcb'] := allard_lift_bound hb.
apply: (limr_ge hcb); apply: nearW=> r.
apply: divr_ge0; last exact: fine_ge0 (measure_nonnegative hWm _).
exact: (allard_ball_integral_ge0 x r (allard_lift_continuous hb.1) hcb').
Qed.

(** Source for [allard_disintegration_one]: Allard 3.3, p. 430:
    V^{(x)}(1) = 1 whenever ‖V‖ B(x, r) > 0 for every r > 0. Supporting
    lemma. *)
Lemma allard_disintegration_one (x : RnM) :
  (forall r, 0 < r -> (0 < W (cb x r))%E) ->
  varifold_quotient V x (fun _ => 1) r @[r --> 0^'+] --> (1 : R) /\
  varifold_disintegration V x (fun _ => 1) = 1.
Proof.
move=> hpos.
have hc : varifold_quotient V x (fun _ => 1) r @[r --> 0^'+] --> (1 : R).
  apply: (allard_near_limit (cvg_cst (1 : R)))=> r hr.
  have hf : fine (W (cb x r)) != 0.
    by rewrite gt_eqF // fine_gt0 // hpos //= ltey_eq allard_ball_weight_finite.
  by rewrite /varifold_quotient allard_ball_integral_one divff.
split=> //; rewrite /varifold_disintegration; apply: cvg_lim=> //.
exact: Rhausdorff.
Qed.

(** Source for [allard_disintegration_radon]: Allard 3.3, p. 430: at a
    point x where ‖V‖ B(x, r) > 0 for r > 0 and V^{(x)}(β) exists for every
    β ∈ K(G(n, k)), V^{(x)} is given by a Radon measure on G(n, k) of total
    mass 1 (rem:2.6(2), Federer 2.5.13–2.5.14). Supporting lemma. *)
Lemma allard_disintegration_radon (x : RnM) :
  (forall r, 0 < r -> (0 < W (cb x r))%E) ->
  (forall beta, KA beta -> cvg (varifold_quotient V x beta r @[r --> 0^'+])) ->
  exists nu : set GA -> \bar R, [/\ is_measure nu, is_radon_measure nu,
    nu setT = 1%E &
    forall beta, KA beta ->
      radon_value nu beta = varifold_disintegration V x beta].
Proof.
move=> hpos hcv.
have [nu [hnm [hnr hval]]] := radon_value_representation
  (A := varifold_disintegration V x) (@metric_hausdorff R GA)
  (@projection_grassmann_locally_compact R n k)
  (fun f g hf hg => allard_disintegration_add hf hg (hcv f hf) (hcv g hg))
  (fun c f hf => allard_disintegration_scale c hf (hcv f hf))
  (fun f hf hp => allard_disintegration_ge0 hf (hcv f hf) hp).
exists nu; split=> //.
have h1K : KA (fun _ => 1).
  by apply: allard_KA_continuous;
    exact: (@cst_continuous GA (real_line_metric R) 1).
have hv1 : radon_value nu (fun _ => 1) = 1.
  by rewrite hval // (allard_disintegration_one hpos).2.
have h2 := radon_value_integral hnm hnr h1K.
rewrite hv1 in h2.
pose s (S : GA) : real_line_metric R := 1.
have hs : is_characteristic_function [set: GA] s by split=> // S /(_ I).
have hsm : measure_measurable nu [set: GA].
  apply: (borel_regular_borel_measurable hnm (radon_borel_regular hnm hnr)).
  exact: closed_borel_set (@closedT GA).
have h3 := measure_positive_characteristic_integral hnm hs hsm ltr01.
have e : (fun S : GA => 1 * s S) = (fun _ => 1)
  by apply: funext=> S; rewrite mul1r.
rewrite e mul1e in h3.
exact: measure_integral_unique h3 h2.
Qed.

(** Source for [allard_disintegration_unit_integral]: the last part of the
    proof of Allard 3.3, p. 430, for α ∈ K(R^n × G(n, k)) with 0 ≤ α ≤ 1
    and α = 0 outside B(0, j) × G(n, k): ∫ α dV = ∫ V^{(x)}(α_x) d‖V‖ x.
    The derivative g of nu_α with respect to ‖V‖ (Federer 2.9.2,
    2.9.5–2.9.7) satisfies ∫ g d‖V‖ = nu_α(R^n) = ∫ α dV, and the uniform
    continuity of α gives g(x) = V^{(x)}(α_x) at almost all x. Supporting
    lemma. *)
Lemma allard_disintegration_unit_integral (w : GB -> R) (j : nat)
    (Z : set RnM) :
  KB w -> (forall z, 0 <= w z <= 1) ->
    (forall z : GB, ~ cball j z.1 -> w z = 0) ->
  measure_almost_everywhere W Z ->
  (forall x, Z x -> (forall r, 0 < r -> (0 < W (cb x r))%E) /\
    forall beta, KA beta -> cvg (varifold_quotient V x beta r @[r --> 0^'+])) ->
  is_measure_integral W (real_total_integrand
    (fun x => varifold_disintegration V x (fun S => w ((x, S) : GB))))
    (radon_value V w)%:E.
Proof.
move=> hK hw01 hw0 hZ hZp.
have hwc := hK.1.
have [hrm hrr hnm hnb hle] := allard_weight_density_facts hwc hw01.
have h0 := radon_value_integral hVm hVr
  (@compactly_supported_zero_function R GB).
rewrite radon_value_zero // in h0.
have hout : nuw w (~` cball j) = 0%E.
  have h := allard_weight_cut_integral hwc hw01 (borel_set_complement
    (closed_borel_set (@metric_closed_ball_closed R RnM (0 : RnM) j%:R))).
  have e : (fun z : GB => if `[< (~` cball j) z.1 >] then w z else 0) =
      (fun _ => 0).
    by apply: funext=> z; case: asboolP=> // hz; exact: hw0 z hz.
  rewrite e in h; exact: measure_integral_unique h h0.
have [g [_ hgint hgae]] :=
  allard_weight_derivative hWm hWb hWfin hnm hnb hle hout.
have htot : nuw w setT = (radon_value V w)%:E.
  have h := allard_weight_cut_integral hwc hw01
    (closed_borel_set (@closedT RnM)).
  have e : (fun z : GB => if `[< [set: RnM] z.1 >] then w z else 0) = w.
    by apply: funext=> z; rewrite asboolT.
  rewrite e in h; exact: measure_integral_unique h
    (radon_value_integral hVm hVr hK).
rewrite htot in hgint.
apply: (measure_integral_almost_equal hWm hgint).
apply: (measure_almost_everywhere_mono hWm _
  (measure_almost_everywhere_and hWm hZ hgae))=> x [hZx hgx].
have [hpos hcv] := hZp x hZx.
exists (g x)%:E; split; first exact/real_total_integrand_graph.
apply/real_total_integrand_graph; congr EFin.
pose wx (S : GA) := w ((x, S) : GB).
have hwxK : KA wx := allard_section_K x hK.
have hL := hcv wx hwxK.
have hcw z : `|w z| <= 1 by have /andP [h1 h2] := hw01 z; rewrite ger0_norm.
have hcl (z : GB) : `|wx z.2| <= 1 by exact: hcw.
have hlc := allard_lift_continuous hwxK.1.
have hdc : continuous ((fun z : GB => w z - wx z.2) : GB -> real_line_metric R).
  by move=> z; apply: (@continuousB R R^o GB); [exact: hwc|exact: hlc].
have hd2 z : `|w z - wx z.2| <= 2.
  apply: le_trans (ler_normB _ _) _; have := hcw z; have := hcl z; lra.
have key e : 0 < e -> `|g x - varifold_disintegration V x wx| <= 3 * e.
  move=> he.
  have [d0 hd0 hu] := allard_uniform_continuity hK he.
  have [d1 [hd1 hq]] := hgx e he.
  move/(@cvgrPdist_lt _ R^o): hL=> /(_ e he) hnear.
  have hall : \forall r \near 0^'+, [/\ 0 < r, r < d0, r < d1 &
      `|varifold_disintegration V x wx - varifold_quotient V x wx r| < e].
    near=> r; split.
    - near: r; exact: nbhs_right_gt.
    - near: r; exact: nbhs_right_lt.
    - near: r; exact: nbhs_right_lt.
    - near: r; exact: hnear.
  have [r [hr hr0 hr1 hrL]] := filter_ex hall.
  have hqr := hq r (andb_true_intro (conj hr hr1)).
  rewrite (allard_weight_ball_integral x r hwc hw01) /= in hqr.
  have hf : 0 < fine (W (cb x r)).
    by rewrite fine_gt0 // hpos //= ltey_eq allard_ball_weight_finite.
  have hdiff : `|vbi x r w / fine (W (cb x r)) - varifold_quotient V x wx r|
      <= e.
    rewrite /varifold_quotient -mulrBl.
    rewrite -(allard_ball_integral_sub x r hwc hcw hlc hcl).
    rewrite normrM normfV (gtr0_norm hf) ler_pdivrMr //.
    apply: (allard_ball_integral_bound (c := 2) hdc hd2)=> z hz.
    apply: ltW; apply: hu.
    rewrite grassmann_bundle_distanceE /= mdistxx gt_max hd0 andbT.
    by rewrite metric_sym; apply: le_lt_trans hz hr0.
  move: hqr hdiff hrL; rewrite !ler_norml ltr_norml.
  move=> /andP [h1 h1'] /andP [h2 h2'] /andP [h3 h3'].
  by apply/andP; split; lra.
case: (ltrP 0 `|g x - varifold_disintegration V x wx|)=> [hp|hle0].
  have hq : 0 < `|g x - varifold_disintegration V x wx| / 4.
    by rewrite divr_gt0.
  have := key _ hq; lra.
by move: hle0; rewrite normr_le0 subr_eq0=> /eqP ->.
Unshelve. all: by end_near.
Qed.

(** Source for [allard_disintegration_integral]: Allard 3.3, p. 430:
    ∫ α dV = ∫ V^{(x)}(α_x) d‖V‖ x for α ∈ K(R^n × G(n, k)). The support of
    α lies in some B(0, j) × G(n, k), and α = a (w⁺ − w⁻) with
    w⁺ = a^{-1} sup{α, 0} and w⁻ = a^{-1} sup{−α, 0}, to which
    [allard_disintegration_unit_integral] applies; V^{(x)} is linear on
    K(G(n, k)) for x ∈ Z. Supporting lemma. *)
Lemma allard_disintegration_integral (alpha : GB -> R) (Z : set RnM) :
  measure_almost_everywhere W Z ->
  (forall x, Z x -> (forall r, 0 < r -> (0 < W (cb x r))%E) /\
    forall beta, KA beta -> cvg (varifold_quotient V x beta r @[r --> 0^'+])) ->
  KB alpha ->
  is_measure_integral W (real_total_integrand
    (fun x => varifold_disintegration V x (fun S => alpha ((x, S) : GB))))
    (radon_value V alpha)%:E.
Proof.
move=> hZ hZp hK.
have [c [hc0 hc]] := compact_support_uniform_bound hK.
have hsc : compact (pi @` real_function_support alpha).
  apply: continuous_compact; last exact: hK.2.
  apply: continuous_subspaceT; exact: grassmann_bundle_point_continuous.
have [j hj] := allard_compact_origin_ball hsc.
have hal0 (z : GB) : ~ cball j z.1 -> alpha z = 0.
  move=> hz; apply: contrapT=> hnz; apply: hz; apply: hj; exists z=> //.
  exact: subset_closure.
have hlat := @compactly_supported_continuous_functions_lattice R GB.
pose m (z : GB) := Num.min (alpha z) 0.
have hmK : KB m := function_lattice_minimum hlat hK
  (@compactly_supported_zero_function R GB).
pose a := c + 1.
have ha : 0 < a by rewrite /a ltr_wpDl.
pose wp (z : GB) := a^-1 * (alpha z - m z).
pose wm (z : GB) := a^-1 * (-1 * m z).
have hwpK : KB wp := compactly_supported_real_scale a^-1 (allard_K_sub hK hmK).
have hwmK : KB wm :=
  compactly_supported_real_scale a^-1 (compactly_supported_real_scale (-1) hmK).
have hunit t : 0 <= t <= c -> 0 <= a^-1 * t <= 1.
  move=> /andP [h0 h1];
  rewrite mulrC ler_pdivrMr // mul1r divr_ge0 ?(ltW ha) //=.
  by rewrite /a; lra.
have hca z : - c <= alpha z <= c by rewrite -ler_norml.
have hwp01 z : 0 <= wp z <= 1.
  apply: hunit; rewrite /m; have /andP [hl hh] := hca z.
  case: (leP 0 (alpha z))=> h.
    by rewrite subr0 h hh.
  by rewrite subrr lexx hc0.
have hwm01 z : 0 <= wm z <= 1.
  apply: hunit; rewrite /m; have /andP [hl hh] := hca z.
  case: (leP 0 (alpha z))=> h.
    by rewrite mulr0 lexx hc0.
  by rewrite mulN1r; apply/andP; split; lra.
have hm0 z : ~ cball j z.1 -> m z = 0.
  by move=> hz; rewrite /m (hal0 z hz) minxx.
have hwp0 z : ~ cball j z.1 -> wp z = 0.
  by move=> hz; rewrite /wp (hal0 z hz) (hm0 z hz) subrr mulr0.
have hwm0 z : ~ cball j z.1 -> wm z = 0.
  by move=> hz; rewrite /wm (hm0 z hz) !mulr0.
have hdec z : alpha z = a * wp z + - a * wm z.
  have ea : a * a^-1 = 1 := mulfV (lt0r_neq0 ha).
  by rewrite /wp /wm !mulrA ea mul1r mulNr ea mulN1r opprK mul1r subrK.
have Fp := allard_disintegration_unit_integral hwpK hwp01 hwp0 hZ hZp.
have Fm := allard_disintegration_unit_integral hwmK hwm01 hwm0 hZ hZp.
have hcomb := real_total_integral_add hWm (real_total_integral_scale hWm a Fp)
  (real_total_integral_scale hWm (- a) Fm).
have hval : radon_value V alpha =
    a * radon_value V wp + - a * radon_value V wm.
  have eal : alpha = (fun z => a * wp z + - a * wm z).
    by apply: funext=> z; exact: hdec z.
  rewrite {1}eal (radon_value_add hVm hVr
    (compactly_supported_real_scale a hwpK)
    (compactly_supported_real_scale (- a) hwmK)).
  by rewrite (radon_value_scale a hVm hVr hwpK)
    (radon_value_scale (- a) hVm hVr hwmK).
rewrite hval; apply: (measure_integral_almost_equal hWm hcomb).
apply: (measure_almost_everywhere_mono hWm _ hZ)=> x hx.
have [_ hcv] := hZp x hx.
have hpx := allard_section_K x hwpK.
have hmx := allard_section_K x hwmK.
have hpx' := compactly_supported_real_scale a hpx.
have hmx' := compactly_supported_real_scale (- a) hmx.
exists (a * varifold_disintegration V x (fun S => wp ((x, S) : GB)) +
  - a * varifold_disintegration V x (fun S => wm ((x, S) : GB)))%:E.
split; first exact/real_total_integrand_graph.
apply/real_total_integrand_graph; congr EFin.
have ex : (fun S : GA => alpha ((x, S) : GB)) =
    (fun S => (fun S => a * wp ((x, S) : GB)) S +
      (fun S => - a * wm ((x, S) : GB)) S).
  by apply: funext=> S; exact: hdec.
rewrite ex (allard_disintegration_add hpx' hmx' (hcv _ hpx') (hcv _ hmx')).
by rewrite (allard_disintegration_scale a hpx (hcv _ hpx))
  (allard_disintegration_scale (- a) hmx (hcv _ hmx)).
Qed.

(** Source for [allard_3_3]: Allard 3.3, p. 430; blueprint al:3.3, for
    M = U = R^n. For ‖V‖ almost all x the limit V^{(x)}(β) exists for every
    β ∈ K(G(n, k)) and V^{(x)} is a Radon measure on G(n, k) with
    V^{(x)}(G(n, k)) = 1; [x ↦ V^{(x)}(β)] is ‖V‖ measurable for
    β ∈ K(G(n, k)); and ∫ α dV = ∫ V^{(x)}(α_x) d‖V‖ x for
    α ∈ K(R^n × G(n, k)). The support condition is void for M = R^n.
    Direct formalisation. *)
Theorem allard_3_3 :
  [/\ measure_almost_everywhere W [set x |
      (forall beta, KA beta ->
        cvg (varifold_quotient V x beta r @[r --> 0^'+])) /\
      exists nu : set GA -> \bar R, [/\ is_measure nu, is_radon_measure nu,
        nu setT = 1%E &
        forall beta, KA beta ->
          radon_value nu beta = varifold_disintegration V x beta]],
    forall beta, KA beta -> is_measure_measurable_function W
      (real_total_integrand (fun x => varifold_disintegration V x beta)) &
    forall alpha, KB alpha -> is_measure_integral W (real_total_integrand
      (fun x => varifold_disintegration V x (fun S => alpha ((x, S) : GB))))
      (radon_value V alpha)%:E].
Proof.
have [Z [hZ hZp]] := allard_disintegration_cvg.
split.
- apply: (measure_almost_everywhere_mono hWm _ hZ)=> x hx.
  have [hpos hcv] := hZp x hx.
  by split=> //; exact: allard_disintegration_radon hpos hcv.
- by move=> beta hb; exact: (allard_quotient_limit hb).2.
- by move=> alpha ha; exact: allard_disintegration_integral hZ hZp ha.
Qed.

End Disintegration.
