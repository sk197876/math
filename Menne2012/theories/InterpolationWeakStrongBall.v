(** Menne (2012), Lemma 6.3, pp. 37–38, for a scalar weak
    derivative when q = s = 2 and xi = 1. Restrict the
    weak derivative to the convex insets and assemble their
    bounds. In base dimension greater than two apply the
    subcritical estimate of Lemma 6.1 to each inset. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions EuclideanBallVolume
  InnerMetric InnerNorm InnerConvex HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  CoveringFamilyUP MetricClosedBalls NormLinearDomainLaws NormBoundedLinearTopology EuclideanDistributionMeasureContext
  MeasureUP MeasureBasic MeasureRestriction MeasureIntegralUP SummableRealFunctionUP TotalLoneSummability
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP RealPower.
From GT2001 Require Import WeakDerivative WeakDerivativeRestriction SobolevTraceGradientApproximation MollificationLpRestriction.
From Menne2012 Require Import InterpolationScalarStrongPatch InterpolationBallNormAssembly InterpolationPatchConstants
  InterpolationCoverScale InterpolationPatchMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InterpolationWeakStrongBall.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation Y := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation B := (@metric_open_ball R X).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Variables (a : X) (r lambda p : R) (A : set X) (u f : X -> R) (w : 'I_m -> X -> R).
Local Notation U := (B a r).
Local Notation rho := (@menne_6_3_cover_scale R m lambda).
Local Notation P b := (U `&` B b rho).
Local Notation L S q := (total_scalar_lp (measure_restrict Leb S) (q:R)%:E).
Local Notation N S q := (finite_total_scalar_lp_norm (measure_restrict Leb S) (q:R)%:E).
Local Notation q := ((m%:R-1)/(m%:R) : R).
Local Notation K := (real_power omega q*(1-q)^-1).
Local Notation C := (2*K*(p/(p-1))).
Local Notation Gamma := (2*C/m%:R).
Local Notation W w x := ([ffun j : 'I_m => w j x] : X).
Hypothesis interior_U : forall x, U x -> norm_domain_interior NX (U : set Y) x.

Theorem menne_6_3_ltwo_weak_scalar_ball_from_convex (gamma : R) :
  (0 < m)%N -> 1 <= p <= 2 -> 0 <= gamma ->
  0 < lambda -> 0 < r -> lambda <= omega*r^+m/2 ->
  measure_measurable Leb A -> A `<=` U -> (Leb (U `\` A) <= lambda%:E)%E ->
  L U 1 u -> L U 2 f -> (forall x, U x -> NX (W w x) <= f x) ->
  (forall j, @has_weak_derivative R m (U : set Y) interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  (forall (V F : set X) (v z mass : R) (interior_V : forall x, V x -> norm_domain_interior NX (V : set Y) x),
    0 < 2*rho -> 0 < z -> 0 < v -> open V -> is_inner_convex V -> measure_measurable Leb F -> F `<=` V ->
    (forall x y, V x -> V y -> NX (y-x) <= 2*rho) ->
    L V 1 u -> L F 1 u -> L V 2 f -> (forall x, V x -> NX (W w x) <= f x) ->
    (forall j, @has_weak_derivative R m (V : set Y) interior_V 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
    measure_restrict Leb F setT=z%:E -> measure_restrict Leb V setT=v%:E ->
    is_measure_integral (measure_restrict Leb F) (real_total_integrand u) mass%:E ->
    L V 2 u /\ N V 2 u <= (gamma*(2*rho)^+m/z)*(real_power v (p^-1-(2:R)^-1)*N V 2 f) +
      real_power v (2:R)^-1/z*N F 1 u) ->
  L U 2 u /\ N U 2 u <=
    ((2:R)^+(4 * m + 1)*(gamma*omega^-1*(2:R)^+(3 * m + 2)))*real_power lambda (p^-1-(2:R)^-1)*N U 2 f +
    (2:R)^+(5 * m + 2)*real_power lambda ((2:R)^-1-1)*N A 1 u.
Proof.
move=> dim0 p_range gamma0 lambda0 r0 lambda_cap measured_A AU missing Lu Lf grad weak convex_estimate.
have [_ [/andP[rho0 _] [size _]]] := @menne_6_3_cover_scale_calculation R m lambda r dim0 lambda0 r0 lambda_cap.
have restriction B D (DB : D `<=` B) :
    measure_restrict (measure_restrict Leb B) D = measure_restrict Leb D.
  apply: funext=> H; rewrite /measure_restrict setIA.
  have -> : B `&` D=D by apply/seteqP; split=> x; [by move=> []|move=> Dx; split=> //; exact: DB].
  by [].
have restrict_U D k v : D `<=` U -> measure_measurable Leb D -> 1 <= k -> L U k v -> L D k v.
  move=> DU measured_D k1 v_L.
  have h := @gt_7_2_restriction_lp_bound R X (measure_restrict Leb U) (measure_restrict_is_measure LM U)
    k k1 D (measure_restrict_measurable _ measured_D) v v_L.
  by rewrite (restriction _ _ DU) in h; exact: h.1.
have Lu_A := restrict_U A 1 u AU measured_A (lexx _) Lu.
apply: (@menne_6_3_ltwo_ball_from_patches R m a r lambda p gamma A u f
  dim0 lambda0 r0 lambda_cap gamma0 measured_A AU Lu Lu_A Lf)=> b Ub.
pose E := P b.
pose F := A `&` E.
have [measured_E [measured_F [v [z [value_E [value_F [/andP[v_low v_high] [/andP[z_low z_high] lambda_z]]]]]]]] :=
  @menne_6_3_patch_measure_bounds R m a b r lambda A dim0 lambda0 r0 lambda_cap Ub measured_A missing.
have z0 := lt_le_trans lambda0 lambda_z.
have v0 := lt_le_trans z0 z_high.
have open_E : open E := openI (metric_open_ball_open a r) (metric_open_ball_open b rho).
have open_E_norm : @open Y E.
  exact: ((continuousP _).1 (@euclidean_distribution_norm_to_inner R m) E open_E).
have interior_E : forall x, E x -> norm_domain_interior NX (E : set Y) x.
  move=> x Ex; apply: (norm_domain_interior_neighbourhood GX _ _).2.
  exact: open_nbhs_nbhs (conj open_E_norm Ex).
have convex_ball c t : is_inner_convex (B c t).
  have same : B c t = [set x : X | NX (x-c) < t].
    by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
  by rewrite same; exact: (@norm_open_ball_convex R (R_n R m) NX GX c t).
have convex_E : is_inner_convex E.
  by move=> x y [Ux Bx] [Uy By] t t0 t1; split; [exact: (convex_ball a r x y Ux Uy t t0 t1)|exact: (convex_ball b rho x y Bx By t t0 t1)].
have EU : E `<=` U by move=> x [].
have FE : F `<=` E by move=> x [].
have FU : F `<=` U := subset_trans FE EU.
have diam x y : E x -> E y -> NX (y-x) <= 2*rho.
  move=> [_ Bx] [_ By]; rewrite -inner_metric_distanceE.
  apply: le_trans (metric_triangle y b x) _.
  have twice : rho+rho = 2*rho by ring.
  rewrite (metric_sym y b) -twice; exact: ltW (ltrD By Bx).
have LuE := restrict_U E 1 u EU measured_E (lexx _) Lu.
have LuF := restrict_U F 1 u FU measured_F (lexx _) Lu.
have two1 : 1 <= (2:R) by rewrite ler1n.
have LfE := restrict_U E 2 f EU measured_E two1 Lf.
have weak_E j := @gt_7_3_weak_derivative_restriction R m (U : set Y) (E : set Y) interior_U interior_E EU
  1%N (gt_one_coordinate_multiindex j) u (w j) (weak j).
have area_E : measure_restrict Leb E setT=v%:E by rewrite /measure_restrict setIT value_E.
have area_F : measure_restrict Leb F setT=z%:E by rewrite /measure_restrict setIT value_F.
have [mass integral] := @total_lone_summable_real R X (measure_restrict Leb F) (measure_restrict_is_measure LM F) u LuF.
have [Lu2 patch] := convex_estimate E F v z mass interior_E
  (mulr_gt0 (ltr0n R 2) rho0) z0 v0 open_E convex_E measured_F FE diam
  LuE LuF LfE (fun x Ex => grad x (EU x Ex)) weak_E area_F area_E integral.
split=> //.
have grad0 := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (measure_restrict_is_measure LM E) (2:R)%:E) LfE.
have lower0 := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (measure_restrict_is_measure LM F) (1:R)%:E) LuF.
have estimate := @menne_6_3_patch_constants R m lambda omega rho v z p 2 1 2 gamma (N E 2 u) (N E 2 f) (N F 1 u)
  lambda0 (@euclidean_unit_ball_volumeE R m).2 rho0 size lambda_z z_high v_high
  p_range (andb_true_intro (conj (lexx (1:R)) two1)) gamma0 grad0 lower0.
rewrite invr1 (real_power_one_exponent (ltW z0)) in estimate.
exact: estimate patch.
Qed.

Theorem menne_6_3_ltwo_weak_scalar_ball :
  (2 < m)%N -> 1 < p -> p < 2 -> p^-1 = 1/2+(m%:R)^-1 ->
  0 < lambda -> 0 < r -> lambda <= omega*r^+m/2 ->
  measure_measurable Leb A -> A `<=` U -> (Leb (U `\` A) <= lambda%:E)%E ->
  L U 1 u -> L U 2 f -> (forall x, 0 <= f x) -> (forall x, U x -> NX (W w x) <= f x) ->
  (forall j, @has_weak_derivative R m (U : set Y) interior_U 1%N (gt_one_coordinate_multiindex j) u (w j)) ->
  L U 2 u /\ N U 2 u <=
    ((2:R)^+(4 * m + 1)*(Gamma*omega^-1*(2:R)^+(3 * m + 2)))*real_power lambda (m%:R)^-1*N U 2 f +
    (2:R)^+(5 * m + 2)*real_power lambda (- (2:R)^-1)*N A 1 u.
Proof.
move=> dim p1 p2 exp lambda0 r0 lambda_cap measured_A AU missing Lu Lf f0 grad weak.
have dim0 : (0 < m)%N := ltn_trans (ltn_trans (ltnSn 0) (ltnSn 1)) dim.
have m0 : (0:R) < m%:R by rewrite ltr0n.
have p0 := lt_trans ltr01 p1.
have gap_q : 0 < 1-q by rewrite subr_gt0 ltr_pdivrMr // mul1r ltrBlDl ltrDr ltr01.
have K0 : 0 <= K by apply: mulr_ge0 (real_power_nonnegative _ _) _; rewrite invr_ge0 ltW.
have ratio0 : 0 <= p/(p-1) by apply: divr_ge0 (ltW p0) _; rewrite subr_ge0 ltW.
have C0 : 0 <= C := mulr_ge0 (mulr_ge0 (ler0n R 2) K0) ratio0.
have Gamma0 : 0 <= Gamma := divr_ge0 (mulr_ge0 (ler0n R 2) C0) (ltW m0).
have p_range : 1 <= p <= 2 by rewrite !ltW.
have exponent : p^-1-(2:R)^-1 = (m%:R:R)^-1 by rewrite exp mul1r addrAC subrr add0r.
have half_minus_one : (2:R)^-1-1 = - (2:R)^-1.
  have half := splitr (1:R); rewrite mul1r in half; lra.
suff estimate : L U 2 u /\ N U 2 u <=
    ((2:R)^+(4 * m + 1)*(Gamma*omega^-1*(2:R)^+(3 * m + 2)))*
      real_power lambda (p^-1-(2:R)^-1)*N U 2 f +
    (2:R)^+(5 * m + 2)*real_power lambda ((2:R)^-1-1)*N A 1 u.
  by move: estimate; rewrite exponent half_minus_one.
apply: (@menne_6_3_ltwo_weak_scalar_ball_from_convex Gamma
  dim0 p_range Gamma0 lambda0 r0 lambda_cap measured_A AU missing Lu Lf grad weak).
move=> V F v z mass interior_V diam0 z0 v0 open_V convex_V measured_F FV diameter LV LF Lf_V bound_V weak_V area_F area_V integral.
exact: (@menne_6_3_ltwo_scalar_strong_patch R m V F u f w interior_V p (2*rho) v z mass
  dim p1 p2 exp diam0 z0 v0 open_V convex_V measured_F FV diameter
  LV LF Lf_V f0 bound_V weak_V area_F area_V integral).
Qed.

End InterpolationWeakStrongBall.
