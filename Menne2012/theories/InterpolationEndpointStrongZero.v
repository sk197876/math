(** Menne (2012), proof of Lemma 6.1 at zeta = 1.
    For a bounded nonnegative function vanishing on a positive
    measure averaging set, apply the weak estimate to each
    dyadic band. The sum of the gradient costs is its L¹ cost. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  InnerMetric InnerNorm InnerConvex HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureIntegralAlmostEquality RealTotalCharacteristicBounds SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpFiniteSeminorm TotalLoneSummability
  FunctionLatticeSeminormUP TotalScalarCutoff FiniteMeasureBoundedNorm RealPower.
From Federer Require Import LatticeL1ApproximationLaws AdmissibleDeformationRectifiableRestriction.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation PotentialLpHolder.
From Menne2012 Require Import InterpolationWeakConvex InterpolationWeakDerivativeBand
  InterpolationDisjointBands InterpolationEndpointBandCost InterpolationEndpointIntegral AdjointBoundedLpError.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationEndpointStrongZero.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation Y := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation measure_Leb := (@euclidean_lebesgue_is_measure R m).
Variables (U A : set X) (u f : X -> R) (w : 'I_m -> X -> R).
Hypothesis interior_U : forall x, U x -> norm_domain_interior NX (U : set Y) x.
Local Notation mu := (measure_restrict Leb U).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb U).
Local Notation avg := (measure_restrict Leb A).
Local Notation measure_avg := (measure_restrict_is_measure measure_Leb A).
Local Notation L := (total_scalar_lp mu (1:R)%:E).
Local Notation N := (finite_total_scalar_lp_norm mu (1:R)%:E).
Local Notation W w x := ([ffun j : 'I_m => w j x] : X).
Variables (dmax volume_U volume_A M : R).
Local Notation c := (dmax^+m/(m%:R*volume_A)).
Local Notation q := ((m%:R:R)/(m%:R-1)).
Local Notation K := (m%:R*euclidean_unit_ball_volume R m).
Local Notation C := (4*(2*c)*real_power K q^-1).

Theorem menne_6_1_lone_strong_zero_average (p : R) :
  (1 < m)%N -> 0 < dmax -> 0 < volume_A -> 0 <= M -> open U -> is_inner_convex U ->
  measure_measurable Leb A -> A `<=` U -> (forall x y, U x -> U y -> NX (y-x) <= dmax) ->
  L u -> L f -> (forall x, 0 <= u x <= M) -> (forall x, 0 <= f x) ->
  (forall x, A x -> u x=0) -> (forall x, U x -> NX (W w x) <= f x) ->
  (forall b, measure_measurable mu [set x | b < u x]) ->
  (forall j, @has_weak_derivative R m (U : set Y) interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  avg setT = volume_A%:E -> mu setT=volume_U%:E ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (u x) q)) p%:E ->
  p <= real_power (4*C*N f) q.
Proof.
move=> dim dmax0 vol_A0 M0 open_U convex measured_A AU diameter Lu Lf bound_u f0 vanishes majorant
  measured_levels weak area_A area_U integral.
have m1 : (1:R) < m%:R by rewrite ltr1n.
have m0 := lt_trans ltr01 m1.
have denom : 0 < (m%:R:R)-1 by rewrite subr_gt0.
have q1 : 1 <= q by rewrite ler_pdivlMr // mul1r lerBlDr lerDl ler01.
have c0 : 0 < c by rewrite divr_gt0 ?mulr_gt0 ?exprn_gt0.
have C0 : 0 <= C := mulr_ge0 (mulr_ge0 (ler0n R 4) (mulr_ge0 (ler0n R 2) (ltW c0)))
  (real_power_nonnegative _ _).
have N0 := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws measure_mu (1:R)%:E) Lf.
apply: (@menne_6_1_endpoint_remove_lower_level R X mu u q C (N f) volume_U p
  measure_mu q1 C0 N0 area_U integral).
move=> d d0.
pose j := Num.bound (M/d).
pose level (i : nat) := d*(2:R)^+i.
have level0 i : 0 < level i by rewrite /level mulr_gt0 ?exprn_gt0 ?ltr0n.
have wide : M <= level j.+1.
  have archi : M/d < j%:R by apply: archi_boundP; exact: divr_ge0 M0 (ltW d0).
  have nat_bound : (j < 2%N ^ j.+1)%N := ltn_trans (ltnSn j) (@ltn_expl 2 j.+1 isT).
  have next : (j%:R:R) < (2:R)^+j.+1 by rewrite -natrX ltr_nat.
  rewrite /level mulrC -ler_pdivrMr //.
  exact: ltW (lt_trans archi next).
pose band (i : 'I_j) := [set x : X | (level i < u x <= level i.+1)%R].
pose f_i (i : 'I_j) := total_scalar_cutoff (band i) f.
pose high (i : 'I_j) := [set x : X | level i.+1 < u x].
have [costs cost_sum] := @menne_6_1_lone_dyadic_band_costs R X mu u f d j measure_mu d0 Lf f0 measured_levels.
have U_finite : (mu setT < +oo)%E by rewrite area_U ltry.
have finite (i : 'I_j) : mu (high i) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative measure_mu (high i))).
  exact: le_lt_trans (measure_mono measure_mu (subsetT (high i))) U_finite.
pose mass (i : 'I_j) := fine (mu (high i)).
have mass_value i : mu (high i)= (mass i)%:E := esym (fineK (finite i)).
exists j,mass,(fun i => N (f_i i)); split.
- by move=> x; apply/andP; split; [exact: (andP (bound_u x)).1|exact: le_trans (andP (bound_u x)).2 wide].
split.
- move=> i; split; first exact: measured_levels.
  split; first exact: mass_value.
  exact: (function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws measure_mu (1:R)%:E) (costs i).1).
split; last exact cost_sum.
move=> i.
have twice : level i.+1 = 2*level i by rewrite /level exprS mulrCA.
have ordered : level i <= level i.+1 by rewrite twice mulr_natl mulr2n lerDl; exact: ltW (level0 i).
pose clip := @menne_6_1_band R m (level i) (level i.+1) u.
pose dw (j' : 'I_m) x := if (level i < u x <= level i.+1)%R then w j' x else 0.
have const b : L (fun _ : X => b).
  have h := @finite_measure_constant_integral R X mu measure_mu volume_U b area_U.
  have I : is_measure_integral mu (real_total_integrand (fun _ : X => b)) (b*volume_U)%:E.
    by apply: (measure_integral_graph_equivalent _ h)=> x z; rewrite real_total_integrand_graph.
  by apply: (@summable_real_total_lone R X mu measure_mu); exists (b*volume_U).
have shifted b := @total_scalar_lp_subtract R X mu measure_mu (1:R)%:E u (fun _ => b) Lu (const b).
have Lclip : L clip.
  apply: (@total_scalar_lp_subtract R X mu measure_mu (1:R)%:E).
  - exact: (@total_scalar_lp_positive_part R X mu measure_mu (1:R)%:E _ (shifted (level i))).
  exact: (@total_scalar_lp_positive_part R X mu measure_mu (1:R)%:E _ (shifted (level i.+1))).
have grad_bound x : U x -> NX (W dw x) <= f_i i x.
  move=> Ux; case: (boolP (level i < u x <= level i.+1))=> indicator.
  - have h : band i x := indicator.
    have same : W dw x = W w x by apply/ffunP=> j'; rewrite !ffunE /dw indicator.
    by rewrite same /f_i total_scalar_cutoff_on //; exact: majorant.
  have h : ~ band i x by move=> active; move: indicator; rewrite active.
  have same : W dw x = 0 by apply/ffunP=> j'; rewrite !ffunE /dw (negbTE indicator).
  by rewrite same inner_norm0 /f_i total_scalar_cutoff_off.
have integral_zero : is_measure_integral avg (real_total_integrand clip) 0%E.
  have zero := @real_total_zero_integral R X avg measure_avg.
  apply: (@measure_integral_almost_equal R X avg measure_avg _ _ _ zero).
  apply: (@measure_almost_everywhere_mono R X avg measure_avg _ _ _
    (@measure_restrict_almost_everywhere_set R X Leb measure_Leb A)).
  move=> x Ax; exists 0%E; split; first by rewrite real_total_integrand_graph.
  by rewrite real_total_integrand_graph /clip menne_6_1_band_zero // (vanishes x Ax) ltW ?level0.
have weak_clip := @menne_6_1_lone_weak_on_convex R m U A clip (f_i i) dw interior_U
  dmax volume_U volume_A 0 dim dmax0 vol_A0 open_U convex measured_A AU diameter Lclip (costs i).1
  (costs i).2 grad_bound (fun j' => @menne_6_1_weak_derivative_band R m (U : set Y)
    interior_U (level i) (level i.+1) u (w j') j' ordered (weak j')) area_A area_U integral_zero.
have avg0 : (0:R)/volume_A = 0 by rewrite mul0r.
rewrite avg0 in weak_clip; have ratio : (4*c) = 2*(2*c) by ring.
rewrite ratio in weak_clip.
pose binary_clip := @menne_6_1_band R m (level i) (2*level i) u.
have same_clip : clip = binary_clip by rewrite /clip /binary_clip -twice.
rewrite same_clip in weak_clip.
have high_value : mu [set x | 2*level i < u x] = (mass i)%:E by rewrite -twice; exact: mass_value.
have unshifted (t : R) : 0 < t ->
    (mu [set x : X | (2*(2*c)*t < `|binary_clip x|)%R] <=
      (K*real_power (N (f_i i)/t) q)%:E)%E.
  move=> t0; have h := weak_clip t t0.
  have equal : [set x : X | (2*(2*c)*t < `|binary_clip x-0|)%R] =
      [set x : X | (2*(2*c)*t < `|binary_clip x|)%R].
    by apply/seteqP; split=> x; rewrite /mkset subr0.
  by rewrite -equal.
exact: (@menne_6_1_endpoint_band_weak_cost R m U u (level i) (2*c) (N (f_i i)) (mass i)
  dim (level0 _) (mulr_gt0 (ltr0n R 2) c0)
  (function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws measure_mu (1:R)%:E) (costs i).1)
  high_value unshifted).
Qed.

Corollary menne_6_1_lone_strong_zero_average_norm :
  (1 < m)%N -> 0 < dmax -> 0 < volume_A -> 0 <= M -> open U -> is_inner_convex U ->
  measure_measurable Leb A -> A `<=` U -> (forall x y, U x -> U y -> NX (y-x) <= dmax) ->
  L u -> L f -> (forall x, 0 <= u x <= M) -> (forall x, 0 <= f x) ->
  (forall x, A x -> u x=0) -> (forall x, U x -> NX (W w x) <= f x) ->
  (forall b, measure_measurable mu [set x | b < u x]) ->
  (forall j, @has_weak_derivative R m (U : set Y) interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  avg setT = volume_A%:E -> mu setT=volume_U%:E ->
  total_scalar_lp mu q%:E u /\ finite_total_scalar_lp_norm mu q%:E u <= 4*C*N f.
Proof.
move=> dim dmax0 vol_A0 M0 open_U convex measured_A AU diameter Lu Lf bound_u f0 vanishes majorant
  measured_levels weak area_A area_U.
have m1 : (1:R) < m%:R by rewrite ltr1n.
have denom : 0 < (m%:R:R)-1 by rewrite subr_gt0.
have q1 : 1 < q by rewrite ltr_pdivlMr // mul1r ltrBlDr ltrDl ltr01.
have q0 := lt_trans ltr01 q1.
have u0 x : 0 <= u x := (andP (bound_u x)).1.
have [a integral_u] := @total_lone_summable_real R X mu measure_mu u Lu.
have [b [integral_power /andP[b0 _]]] := @menne_7_8_bounded_lone_error_power R X mu measure_mu q M a u
  q1 bound_u integral_u.
have estimate := @menne_6_1_lone_strong_zero_average b dim dmax0 vol_A0 M0 open_U convex measured_A AU diameter
  Lu Lf bound_u f0 vanishes majorant measured_levels weak area_A area_U integral_power.
have abs_u : (fun x => real_power `|u x| q) = (fun x => real_power (u x) q).
  by apply: funext=> x; rewrite ger0_norm.
have hPower : is_measure_integral mu (real_total_integrand (fun x => real_power `|u x| q)) b%:E.
  by rewrite abs_u.
have [Lp norm_eq] := @gt_scalar_lp_of_power R X mu measure_mu q u b (ltW q1) b0 Lu.2.1 hPower.
split; first exact Lp.
have m0 := lt_trans ltr01 m1.
have c0 : 0 <= c := divr_ge0 (exprn_ge0 m (ltW dmax0)) (mulr_ge0 (ltW m0) (ltW vol_A0)).
have C0 : 0 <= C := mulr_ge0 (mulr_ge0 (ler0n R 4) (mulr_ge0 (ler0n R 2) c0))
  (real_power_nonnegative _ _).
have N0 := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws measure_mu (1:R)%:E) Lf.
have value0 := mulr_ge0 (mulr_ge0 (ler0n R 4) C0) N0.
have q_inv0 : 0 < q^-1 by rewrite invr_gt0.
have h := @real_power_monotone R b (real_power (4*C*N f) q) q^-1 b0 estimate q_inv0.
by rewrite norm_eq; rewrite (real_power_root_cancel value0 q0) in h.
Qed.

End InterpolationEndpointStrongZero.
