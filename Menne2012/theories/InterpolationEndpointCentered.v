(** Menne (2012), Lemma 6.1 at zeta = 1 for bounded scalar
    functions. Apply the strong estimate to the part of the
    centred deviation above the level selected by the weak bound.
    The remaining bounded part contributes the level times the
    volume to the reciprocal power of the Sobolev exponent. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  InnerMetric InnerNorm InnerConvex HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP TotalLoneSummability FiniteMeasureBoundedNorm RealPower.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation PotentialLpHolder.
From Menne2012 Require Import InterpolationEndpointCenteredCutoff InterpolationEndpointCenteredLevel
  InterpolationEndpointStrongZero.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationEndpointCentered.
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
Local Notation avg := (measure_restrict Leb A).
Local Notation measure_mu := (measure_restrict_is_measure measure_Leb U).
Local Notation L p := (total_scalar_lp mu p%:E).
Local Notation N p := (finite_total_scalar_lp_norm mu p%:E).
Local Notation W w x := ([ffun j : 'I_m => w j x] : X).
Variables (dmax volume_U volume_A a : R).
Local Notation c v := (dmax^+m/(m%:R*v)).
Local Notation q := ((m%:R:R)/(m%:R-1)).
Local Notation K := (m%:R*euclidean_unit_ball_volume R m).
Local Notation h := (a/volume_A).
Local Notation dev := (fun x : X => u x-h).
Local Notation Ctail := (64*c volume_A*real_power K q^-1).
Local Notation Clevel := (4*c volume_A*real_power (2*K) q^-1).

Theorem menne_6_1_lone_strong_centered_bounded (M : R) :
  (1 < m)%N -> 0 < dmax -> 0 < volume_A -> 0 < volume_U -> 0 <= M -> open U -> is_inner_convex U ->
  measure_measurable Leb A -> A `<=` U -> (forall x y, U x -> U y -> NX (y-x) <= dmax) ->
  L 1 u -> L 1 f -> (forall x, `|u x| <= M) -> (forall x, 0 <= f x) -> (forall x, U x -> NX (W w x) <= f x) ->
  (forall j, @has_weak_derivative R m (U : set Y) interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  avg setT = volume_A%:E -> mu setT=volume_U%:E -> is_measure_integral avg (real_total_integrand u) a%:E ->
  L q dev /\ N q dev <= (Ctail+Clevel)*N 1 f.
Proof.
move=> dim dmax0 vol_A0 vol_U0 M0 open_U convex measured_A AU diameter Lu Lf bound_u f0 grad weak area_A area_U mean.
have m1 : (1:R) < m%:R by rewrite ltr1n.
have m0 := lt_trans ltr01 m1.
have denom : 0 < (m%:R:R)-1 by rewrite subr_gt0.
have q1 : 1 <= q by rewrite ler_pdivlMr // mul1r lerBlDr lerDl ler01.
have q0 := lt_le_trans ltr01 q1.
have c0 : 0 <= c volume_A := divr_ge0 (exprn_ge0 _ (ltW dmax0)) (mulr_ge0 (ltW m0) (ltW vol_A0)).
have clevel0 : 0 <= Clevel := mulr_ge0 (mulr_ge0 (ler0n R 4) c0) (real_power_nonnegative _ _).
have N0 := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws measure_mu (1:R)%:E) Lf.
have vol_order : volume_A <= volume_U.
  rewrite -lee_fin -area_A -area_U /measure_restrict !setIT.
  exact: (@measure_mono R X Leb measure_Leb A U AU).
have const_int b : is_measure_integral mu (real_total_integrand (fun _ : X => b)) (b*volume_U)%:E.
  have hi := @finite_measure_constant_integral R X mu measure_mu volume_U b area_U.
  by apply: (measure_integral_graph_equivalent _ hi)=> x z; rewrite real_total_integrand_graph.
have const b : L 1 (fun _ : X => b).
  by apply: (@summable_real_total_lone R X mu measure_mu); exists (b*volume_U); exact: const_int.
have dev_L1 := @total_scalar_lp_subtract R X mu measure_mu (1:R)%:E u _ Lu (const h).
have approximation e : 0 < e -> L q dev /\ N q dev <= Ctail*N 1 f + Clevel*(N 1 f+e).
  move=> e0.
  pose d := (4*c volume_A)*(N 1 f+e)*real_power (2*K/volume_U) q^-1.
  pose B := U `\` [set x : X | d < `|u x-h|].
  pose v x := Num.max (`|u x-h| - d) 0.
  pose dconst (_ : X) := d.
  have [vB [d0 [measured_B [value_B [half eq_d]]]]] := @menne_6_1_lone_centered_level R m U A u f w interior_U
    dmax volume_U volume_A a e dim dmax0 vol_A0 vol_U0 e0 open_U convex measured_A AU diameter Lu Lf f0 grad
    weak area_A area_U mean.
  have vB0 := lt_le_trans (divr_gt0 vol_U0 (ltr0n R 2)) half.
  have avg_B : measure_restrict Leb B setT=vB%:E by rewrite /measure_restrict setIT; exact value_B.
  have [dv [Lv [bounded [zero [length [weak_v measured_levels]]]]]] :=
    @menne_6_1_centered_cutoff R m U u w interior_U volume_U h d M area_U Lu bound_u (ltW d0) weak.
  have vanish x : B x -> v x=0.
    move=> [_ below]; apply: zero.
    change (is_true (`|u x-h| <= d)).
    by rewrite leNgt; apply/negP.
  have [Lqv bound_v] := @menne_6_1_lone_strong_zero_average_norm R m U B v f dv interior_U dmax volume_U vB
    (M + `|h|) dim dmax0 vB0 (addr_ge0 M0 (normr_ge0 _)) open_U convex measured_B (fun x hx => hx.1) diameter
    Lv Lf bounded f0 vanish (fun x Ux => le_trans (length x) (grad x Ux)) measured_levels weak_v avg_B area_U.
  have cap_coeff : c vB <= 2*c volume_A.
    have half0 : 0 <= (2:R)^-1 by rewrite invr_ge0 ler0n.
    have half_A : volume_A/2 <= vB := le_trans (@ler_wpM2r R (2:R)^-1 half0 _ _ vol_order) half.
    have base := @ler_wpM2l R (m%:R) (ltW m0) _ _ half_A.
    have low0 := mulr_gt0 m0 (divr_gt0 vol_A0 (ltr0n R 2)).
    have high0 := mulr_gt0 m0 vB0.
    have reorder : dmax^+m/(m%:R*(volume_A/2)) = 2*c volume_A by rewrite !invfM invrK; ring.
    rewrite -reorder; apply: (@ler_wpM2l R _ (exprn_ge0 _ (ltW dmax0))).
    by rewrite (@lef_pV2 R _ _ high0 low0).
  have bound_tail : N q v <= Ctail*N 1 f.
    apply: le_trans bound_v _.
    have h := @ler_wpM2r R (32*real_power K q^-1*N 1 f)
      (mulr_ge0 (mulr_ge0 (ler0n R 32) (real_power_nonnegative _ _)) N0) _ _ cap_coeff.
    have leq1 : c vB*(32*real_power K q^-1*N 1 f)=4*(4*(2*c vB)*real_power K q^-1)*N 1 f by ring.
    have leq2 : (2*c volume_A)*(32*real_power K q^-1*N 1 f)=Ctail*N 1 f by ring.
    by rewrite leq1 leq2 in h.
  have int_d : is_measure_integral mu (real_total_integrand (fun x => real_power `|dconst x| q))
      (real_power d q*volume_U)%:E by rewrite /dconst (ger0_norm (ltW d0)); exact: const_int.
  have [Lqd norm_d] := @gt_scalar_lp_of_power R X mu measure_mu q dconst _ q1
    (mulr_ge0 (real_power_nonnegative _ _) (ltW vol_U0)) (const d).2.1 int_d.
  have norm_d_eq : N q dconst = Clevel*(N 1 f+e).
    rewrite norm_d (@real_power_product R (real_power d q) volume_U q^-1 (real_power_nonnegative _ _) (ltW vol_U0)).
    by rewrite (@real_power_root_cancel R d q (ltW d0) q0) eq_d; ring.
  have sum_lp := @total_scalar_lp_add R X mu measure_mu q%:E v dconst Lqv Lqd.
  have dominated x : `|dev x| <= `|v x+dconst x|.
    have vp : 0 <= v x by rewrite /v le_max lexx orbT.
    have order : `|dev x| - d <= v x by rewrite /dev /v le_max lexx.
    have shifted := lerD order (lexx d).
    by rewrite (ger0_norm (addr_ge0 vp (ltW d0))) /dconst; move: shifted; rewrite subrK.
  have Lq_dev := @total_scalar_lp_domination R X mu measure_mu q%:E _ dev sum_lp dev_L1.2.1 dominated.
  split; first exact Lq_dev.
  have ord := @finite_total_scalar_lp_norm_order R X mu measure_mu q%:E _ _ Lq_dev sum_lp dominated.
  have sum_bound := function_seminorm_triangle (finite_total_scalar_lp_norm_laws measure_mu q%:E) Lqv Lqd.
  by apply: le_trans ord (le_trans sum_bound _); rewrite norm_d_eq lerD2r.
have [membership _] := approximation 1 ltr01.
split; first exact membership.
rewrite leNgt; apply/negP=> above.
pose gap := N q dev-(Ctail+Clevel)*N 1 f.
have gap0 : 0 < gap by rewrite /gap subr_gt0.
pose e := gap/(1+Clevel).
have e0 : 0 < e by rewrite /e divr_gt0 // ltr_pwDl.
have [_ approx] := approximation e e0.
have regroup : Ctail*N 1 f+Clevel*(N 1 f+e)=(Ctail+Clevel)*N 1 f+Clevel*e by ring.
have gap_bound : gap <= Clevel*e by rewrite /gap lerBlDl -regroup.
have short : Clevel*e < gap.
  rewrite /e mulrA [Clevel*gap]mulrC ltr_pdivrMr ?ltr_pwDl //.
  by rewrite mulrDr mulr1 ltrDr.
by have := le_lt_trans gap_bound short; rewrite ltxx.
Qed.

End InterpolationEndpointCentered.
