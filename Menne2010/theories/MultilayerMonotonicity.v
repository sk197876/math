(** Menne (2010), Lemma 3.6, pp. 380–383. Multilayer
    monotonicity follows by the first crossing argument and
    the contradiction for the stationary limit. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MetricDensities MeasureSupport
  EuclideanBallVolume RealPower ExtendedPositivePower NonnegativeSum CompactSupportFunctionUP MeasureBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardLocalVarifolds AllardLocalFirstVariation AllardFirstVariationFunctional AllardCompactnessStatement
  AllardWeakTopology.
From Menne2010 Require Import MultilayerStatements MultilayerMonotonicityStatement MultilayerSupportDensity
  MultilayerFiniteNormalisation MultilayerUnitRelocation MultilayerVaryingSequence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerMonotonicity.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation G := (projection_grassmann R n k.+1).
Local Notation pi := (@grassmann_bundle_point R n k.+1).
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Local Notation U S t := (\bigcup_(x in S) @metric_open_ball R X x t).
Local Notation P T := (set_val T : Hom E E).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation exponent := (1-k.+1%:R^-1).

Lemma menne_3_6_positive_slope (Q : nat) (delta s : R) :
  (0 < l)%N -> (0 < Q)%N -> 0 < delta < 1/2 -> 0 < s < 1 ->
  exists epsilon : R, 0 < epsilon /\
  forall (S : set X) (T : G) (r : R) (V : set (L (U S r)) -> \bar R),
    let mu := local_varifold_weight V in
    let variation := @allard_local_total_first_variation R n k.+1 (U S r) V in
    is_local_integral_varifold V ->
    (forall x y, S x -> S y -> N (P T (y-x)) <= s*N (y-x)) ->
    ((Q%:R-1+delta)%:E <= nonnegative_sum S (lower_metric_density k.+1 mu))%E ->
    (forall x p, S x -> measure_support mu x -> 0 < p < r ->
      @menne_good_ball R k.+1 l mu variation (menne_local_tilt T V) epsilon x p) ->
    forall rho, 0 < rho <= r -> (((Q%:R-delta) * omega * rho^+k.+1)%:E <= mu (U S rho))%E.
Proof.
move=> l0 Q0 /andP[delta0 delta_half] /andP[s0 s1].
have q0 : 0 < (Q%:R:R) by rewrite ltr0n.
have q1 : 1 <= (Q%:R:R) by rewrite ler1n.
have omega0 := (@euclidean_unit_ball_volumeE R k.+1).2.
pose c : R := Q%:R-1+delta/2.
pose d : R := Q%:R-delta.
pose b : R := (4*Q%:R)^-1.
pose h : R := 1-b.
have delta2 : delta/2+delta/2 = delta by rewrite -splitr.
have c0 : 0 <= c by rewrite /c; lra.
have cd : c <= d by rewrite /c /d; lra.
have dQ : d <= Q%:R by rewrite /d; lra.
have d0 : 0 <= d := le_trans c0 cd.
have mass0 := mulr_ge0 d0 (ltW omega0).
have b0 : 0 < b by rewrite /b invr_gt0 mulr_gt0 ?ltr0n.
have bQ : b*Q%:R = 1/4 by rewrite /b invfM -mulrA (mulVf (lt0r_neq0 q0)) mulr1 mul1r.
have hQ : h*Q%:R = Q%:R-1/4 by rewrite /h mulrBl mul1r bQ !mul1r.
have enough : c < h*Q%:R by rewrite hQ /c; lra.
have strict_density : c < Q%:R-1+delta by rewrite /c; lra.
have [eta [eta0 density_lower]] := @menne_3_6_support_density R k l b b0.
pose harmonic j : R := (j.+1%:R)^-1.
pose e j := eta*harmonic j.
have harmonic0 j : 0 < harmonic j by rewrite /harmonic invr_gt0 ltr0n.
have harmonic1 j : harmonic j <= 1 by rewrite /harmonic invf_le1 ?ltr0n ?ler1n.
have e0 j := mulr_gt0 eta0 (harmonic0 j).
have e_eta j : e j <= eta.
  by move: (@ler_wpM2l R eta (ltW eta0) _ _ (harmonic1 j)); rewrite mulr1.
have e_zero : (fun j => (e j : R^o)) @ \oo --> (0:R^o).
  by rewrite -[0](@mulr0 R eta); exact: cvgM (cvg_cst eta) (@cvg_harmonic R).
pose D := (2:R)*Q%:R.
pose radius := D+(2+2*D+2*D/s)*Q%:R.
have D0 : 0 <= D by rewrite /D mulr_ge0 ?ler0n.
have radius0 : 0 <= radius.
  have twice0 : 0 <= 2*D := mulr_ge0 (ler0n R 2) D0.
  have gap0 := addr_ge0 (addr_ge0 (ler0n R 2) twice0) (divr_ge0 twice0 (ltW s0)).
  exact: addr_ge0 D0 (mulr_ge0 gap0 (ltW q0)).
pose M : R := Q%:R*omega.
pose C : R := real_power M exponent.
have M0 : 0 <= M := mulr_ge0 (ltW q0) (ltW omega0).
have C0 : 0 <= C := real_power_nonnegative _ _.
pose var_bound j := Q%:R*(e j*C).
pose tilt_bound j := Q%:R*(Q%:R*(e j*M)).
apply: contrapT=> failure.
pose data := ({fset X} * G * (set GB -> \bar R))%type.
have witness j : exists w : data,
    let F := w.1.1 in let T := w.1.2 in let A := w.2 in
    [ /\ F != fset0 /\ (#|`F| <= Q)%N /\ [set` F] `<=` metric_closed_ball (0:X) radius,
      (forall x y, x \in F -> y \in F -> N (P T (y-x)) <= s*N (y-x)),
      is_integral_varifold A /\ (A setT <= (d*omega)%:E)%E,
      (forall p, 0 < p <= 1 -> ((c * omega * p^+k.+1)%:E <= varifold_weight A (U [set` F] p))%E) &
      (total_first_variation A (U [set` F] 1) <= (var_bound j)%:E)%E /\
      forall f : GB -> R, compactly_supported_continuous_functions f -> (forall z, 0 <= f z <= 1) ->
        radon_value A (fun z => f z*mdist T z.2) <= tilt_bound j ].
  apply: contrapT=> no_witness; apply: failure.
  exists (e j); split; first exact: e0.
  move=> S T r V mu variation integral_V slope density_sum small rho radius_bounds.
  rewrite leNgt; apply/negP=> failed; apply: no_witness.
  have density_sum' := lt_le_trans (ltac:(by rewrite lte_fin; exact: strict_density) :
    (c%:E < (Q%:R-1+delta)%:E)%E) density_sum.
  have support_lower (A : set GB -> \bar R) (x : X) :
      is_integral_varifold A -> (A setT < +oo)%E -> measure_support (varifold_weight A) x ->
      (forall p, 0 < p < rho -> (total_first_variation A (metric_closed_ball x p) <=
        (e j)%:E*extended_positive_power (varifold_weight A (metric_closed_ball x p)) exponent)%E) ->
      (h%:E <= lower_metric_density k.+1 (varifold_weight A) x)%E.
    move=> integral finite supported small_A.
    apply: (@density_lower A x rho integral finite (andP radius_bounds).1 supported)=> p pr.
    apply: le_trans (small_A p pr) _.
    apply: lee_wpmul2r; [exact: extended_positive_power_nonnegative | by rewrite lee_fin; exact: e_eta].
  have [F [A [[nonempty card_F] slope_A [integral_A mass_A] lower_A small_A]]] :=
    @menne_3_6_finite_normalisation R k l Q c d h s (e j) S T r rho V c0 cd dQ mass0 enough
      (ltW (e0 j)) radius_bounds integral_V slope density_sum' small support_lower failed.
  have [F' [A' [bounded slope' [integral_A' total_A'] agreement bounds]]] :=
    @menne_3_6_unit_relocation R k.+1 l F T A Q s (e j*C) (e j*M)
      (ltac:(by rewrite -{1}(addn0 k.+1) ltn_add2l)) s0 nonempty card_F integral_A (le_lt_trans mass_A (ltry _))
      (mulr_ge0 (ltW (e0 j)) C0) (mulr_ge0 (ltW (e0 j)) M0) slope_A
      (fun x Fx => (small_A x Fx).1) (fun x Fx => (small_A x Fx).2).
  have mass_A' : (A' setT <= (d*omega)%:E)%E.
    by rewrite total_A' varifold_weightE; exact: le_trans (measure_mono (varifold_measure integral_A.1) (subsetT _)) mass_A.
  exists ((F',T),A'); split.
  - exact: bounded.
  - exact: slope'.
  - by split.
  - move=> p pr; rewrite (agreement p (andP pr).2).
    exact: (lower_A p pr).
  - exact: bounds.
have [w counter] := choice witness.
have var_zero : (fun j => (var_bound j : R^o)) @ \oo --> (0:R^o).
  rewrite -[0](@mulr0 R Q%:R); apply: cvgM (cvg_cst _) _.
  by rewrite -[0](@mul0r R C); exact: cvgM e_zero (cvg_cst C).
have tilt_zero : (fun j => (tilt_bound j : R^o)) @ \oo --> (0:R^o).
  rewrite -[0](@mulr0 R Q%:R); apply: cvgM (cvg_cst _) _.
  rewrite -[0](@mulr0 R Q%:R); apply: cvgM (cvg_cst _) _.
  by rewrite -[0](@mul0r R M); exact: cvgM e_zero (cvg_cst M).
apply: (@menne_3_6_no_varying_plane_multilayer_sequence R k l Q delta s radius
  (fun j => (w j).1.1) (fun j => (w j).1.2) (fun j => (w j).2) var_bound tilt_bound
  delta0 (andb_true_intro (conj (ltW s0) s1)) radius0 mass0 _ _ _ _ _ _ var_zero tilt_zero _).
- by move=> j; case: (counter j).
- by move=> j; case: (counter j).
- by move=> j; case: (counter j)=> _ _ [].
- by move=> j; case: (counter j)=> _ _ [].
- move=> p pr; apply: nearW=> j; by case: (counter j)=> _ _ _ lower _; exact: lower.
- by move=> j; case: (counter j)=> _ _ _ _ [].
- by move=> j; case: (counter j)=> _ _ _ _ [].
Qed.

End MultilayerMonotonicity.

(** Menne (2010), Lemma 3.6, pp. 380–381. *)
Theorem menne_3_6 (R : realType) : @menne_3_6_statement R.
Proof.
move=> l [//|k] Q delta s l0 _ Q0 /andP[delta0 delta1] /andP[s0 s1].
pose delta' := Num.min delta (1/4).
pose s' := (s+1)/2.
have quarter0 : 0 < (1/4:R) by rewrite divr_gt0 ?ltr0n.
have delta'0 : 0 < delta' by rewrite /delta' lt_min delta0 quarter0.
have delta'_delta : delta' <= delta by rewrite /delta' ge_min lexx.
have delta'_quarter : delta' <= 1/4 by rewrite /delta' ge_min lexx orbT.
have delta'_half : delta' < 1/2 by apply: le_lt_trans delta'_quarter _; lra.
have s_sum : s'+s' = s+1 by rewrite /s' -splitr.
have ss' : s <= s' by lra.
have s'0 : 0 < s' by lra.
have s'1 : s' < 1 by lra.
have [epsilon [epsilon0 valid]] := @menne_3_6_positive_slope R k l Q delta' s' l0 Q0
  (andb_true_intro (conj delta'0 delta'_half)) (andb_true_intro (conj s'0 s'1)).
exists epsilon; split=> // S T r V W mu variation tilt Tm r0 slope integral _ density small rho radius_bounds.
have weaker x y : S x -> S y -> inner_norm (@euclidean_inner_productP R (k.+1+l)) (Tm (y-x)) <=
    s'*inner_norm (@euclidean_inner_productP R (k.+1+l)) (y-x).
  move=> Sx Sy; apply: le_trans (slope x y Sx Sy) _.
  exact: (@ler_wpM2r R _ (inner_norm_nonnegative (@euclidean_inner_productP R (k.+1+l)) (y-x)) s s' ss').
have density' : ((Q%:R-1+delta')%:E <= nonnegative_sum S (lower_metric_density k.+1 mu))%E.
  by apply: le_trans _ density; rewrite lee_fin lerD2l.
apply: le_trans _ (valid S T r V integral weaker density' small rho radius_bounds).
rewrite lee_fin -!mulrA; apply: ler_wpM2r.
- exact: mulr_ge0 (ltW (@euclidean_unit_ball_volumeE R k.+1).2) (exprn_ge0 _ (ltW (andP radius_bounds).1)).
- by lra.
Qed.
