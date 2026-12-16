(** Menne (2010), proof of Lemma 3.12(1), pp. 386–388.
    For bounded centres, unit outer radius and a compact range of
    radius ratios, the stationary contradiction gives a uniform
    smallness threshold for the closed-ball mass estimate. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology normedtype sequences.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom
  MetricClosedBalls EuclideanBallVolume RealMetricBackground FlatCompactnessFilters.
From Allard Require Import AllardGrassmann AllardVarifolds AllardExtendedLimits.
From Menne2010 Require Import MultilayerStatements MultilayerOffsetRadii MultilayerUniformOffsetSmallness
  MultilayerNormalisedHeightSequence ConeLowerBoundLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerUniformHeightMass.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation K x r := (@metric_closed_ball R X x r).
Local Notation W F r := (\bigcup_(x in [set` F]) K x r).
Variables (T : projection_grassmann R n k.+1) (Q : nat) (delta1 delta2 s lambda a b M L : R).
Local Notation P := (set_val T : Hom E E).
Local Notation C F f t := (\bigcup_(x in [set` F]) @menne_cone_part R k.+1 l T s x (f x) t).
Local Notation Data := (@menne_3_11_normalised_data R k l T Q delta1 0 a M L).

Theorem menne_3_12_uniform_normalised_mass :
  0 < delta1 < 1 -> 0 < delta2 <= 1 -> 0 <= s < 1 -> @menne_3_12_lambda R k.+1 delta2 s lambda ->
  0 < a -> 0 < b -> 0 <= M -> 0 <= L ->
  exists epsilon : R, 0 < epsilon /\
  forall F f V d t tau, Data epsilon F f V d t -> b*t <= tau <= lambda*t ->
    (varifold_weight V (C F f t) <= ((Q%:R+1-delta2)*omega*t^+k.+1)%:E)%E ->
    (varifold_weight V (W F tau) <= ((Q%:R+delta1)*omega*tau^+k.+1)%:E)%E.
Proof.
move=> delta1_range delta2_range s_range lambda_condition a0 b0 M0 L0.
have [/andP[lambda0 lambda1] _] := lambda_condition.
apply: contrapT=> failure.
pose e j : R := (j.+1%:R)^-1.
pose witness_type := ({fset X} * (X -> X) * (set GB -> \bar R) * R * R * R)%type.
have witness j : exists w : witness_type,
    let F := w.1.1.1.1.1 in let f := w.1.1.1.1.2 in let V := w.1.1.1.2 in
    let d := w.1.1.2 in let t := w.1.2 in let tau := w.2 in
    [ /\ Data (e j) F f V d t, b*t <= tau <= lambda*t,
      (varifold_weight V (C F f t) <= ((Q%:R+1-delta2)*omega*t^+k.+1)%:E)%E &
      (((Q%:R+delta1)*omega*tau^+k.+1)%:E <= varifold_weight V (W F tau))%E ].
  apply: contrapT=> absent; apply: failure.
  exists (e j); split; first by rewrite /e invr_gt0 ltr0n.
  move=> F f V d t tau data bound cone; rewrite leNgt; apply/negP=> excess; apply: absent.
  exists (F,f,V,d,t,tau); split=> //; exact: ltW excess.
have [w counter] := choice witness.
pose F j := (w j).1.1.1.1.1.
pose f j := (w j).1.1.1.1.2.
pose V j := (w j).1.1.1.2.
pose d_ j := (w j).1.1.2.
pose t_ j := (w j).1.2.
pose tau_ j := (w j).2.
have data j : Data (e j) (F j) (f j) (V j) (d_ j) (t_ j).
  by have [valid _ _ _] := counter j.
have radii j : b*t_ j <= tau_ j <= lambda*t_ j by have [_ bounds _ _] := counter j.
have t_bounds j : a <= t_ j <= 1 := offset_target_bounds (data j).
have t_0 j : 0 < t_ j := lt_le_trans a0 (andP (t_bounds j)).1.
have tau_bounds j : b*a <= tau_ j <= 1.
  have [lo hi] := andP (radii j); apply/andP; split.
  - exact: le_trans (@ler_wpM2l R b (ltW b0) _ _ (andP (t_bounds j)).1) lo.
  - have smaller : lambda*t_ j <= t_ j by rewrite -{2}(mul1r (t_ j)) ler_pM2r ?t_0 ?ltW.
    exact: le_trans hi (le_trans smaller (andP (t_bounds j)).2).
have [psi [d [t [increasing t0 sum_radii d_lim t_lim]]]] := @menne_3_11_offset_radii_subsequence R a d_ t_ a0
  t_bounds (fun j => offset_radius_sum (data j)).
pose I : set (real_line_metric R) := [set x | b*a <= x <= 1].
have on_I j : I (tau_ (psi j)) := tau_bounds (psi j).
have compact_I : compact I.
  have same : I = (`[b*a,1]%classic : set (real_line_metric R)).
    apply/seteqP; split=> x.
    - change (b*a <= x <= 1 -> x \in `[b*a,1]); by rewrite interval.in_itv.
    - change (x \in `[b*a,1] -> b*a <= x <= 1); by rewrite interval.in_itv.
  by rewrite same; exact: segment_compact.
have [phi [tau [increasing_phi tau_I tau_lim]]] := @metric_compact_sequence_member R (real_line_metric R) I
  (fun j => tau_ (psi j)) compact_I on_I.
pose pick j := psi (phi j).
have infty_phi := menne_increasing_cvg increasing_phi.
have infty_pick : pick @ \oo --> \oo := cvg_comp phi psi infty_phi (menne_increasing_cvg increasing).
have ds := cvg_comp phi (fun j => (d_ (psi j) : R^o)) infty_phi d_lim.
have ts := cvg_comp phi (fun j => (t_ (psi j) : R^o)) infty_phi t_lim.
have es : (fun j => (e (pick j) : R^o)) @ \oo --> (0:R^o) := cvg_comp pick (fun j => (e j : R^o)) infty_pick (@cvg_harmonic R).
have t1 : t <= 1.
  have eventually_upper : \forall j \near \oo, t_ (pick j) <= 1 by apply: nearW=> j; exact: (andP (t_bounds (pick j))).2.
  exact: (ler_cvg_to ts (cvg_cst _) eventually_upper).
have tau0 : 0 < tau.
  have [lower_tau _] := andP (tau_I : b*a <= tau <= 1).
  exact: lt_le_trans (mulr_gt0 b0 a0) lower_tau.
have tau_t : tau <= lambda*t.
  have eventually_upper : \forall j \near \oo, tau_ (pick j) <= lambda*t_ (pick j) by apply: nearW=> j; exact: (andP (radii (pick j))).2.
  exact: (ler_cvg_to tau_lim (cvgM (cvg_cst _) ts) eventually_upper).
have centre_fixed j x y : x \in F j -> y \in F j -> P (y-x) = 0.
  move=> Fx Fy; have bound := offset_centre_slope (data j) Fx Fy.
  apply/eqP; rewrite -(inner_norm_eq0 IP) eq_le (inner_norm_nonnegative IP) andbT.
  by move: bound; rewrite mul0r.
have offset_fixed j x y : x \in F j -> y \in F j -> P (f j y-f j x) = 0.
  move=> Fx Fy; have bound := offset_image_slope (data j) Fx Fy.
  apply/eqP; rewrite -(inner_norm_eq0 IP) eq_le (inner_norm_nonnegative IP) andbT.
  by move: bound; rewrite mul0r.
apply: (@menne_3_12_no_normalised_height_mass_sequence R k l T Q delta1 delta2 s d t tau lambda M L
  (fun j => F (pick j)) (fun j => f (pick j)) (fun j => V (pick j))
  (fun j => d_ (pick j)) (fun j => t_ (pick j)) (fun j => tau_ (pick j)) (fun j => e (pick j)) (fun j => e (pick j))
  delta1_range delta2_range s_range lambda_condition (andb_true_intro (conj t0 t1)) (ltac:(by rewrite sum_radii))
  (andb_true_intro (conj tau0 tau_t)) M0 L0 ds ts tau_lim).
- by move=> j; split; [exact: (offset_centres_nonempty (data (pick j))) | exact: (offset_centres_cardinal (data (pick j)))].
- by move=> j; exact: (offset_centres_bounded (data (pick j))).
- by move=> j; exact: (centre_fixed (pick j)).
- by move=> j; exact: (offset_fixed (pick j)).
- by move=> j; exact: (offset_displacements (data (pick j))).
- by move=> j; exact: (offset_integral_varifold (data (pick j))).
- by move=> j; exact: (offset_mass_bound (data (pick j))).
- by move=> j; exact: (offset_variation_bound (data (pick j))).
- exact: es.
- exact: es.
- by move=> j; exact: (offset_tilt_bound (data (pick j))).
- move=> p pr; apply: nearW=> j.
  exact: (@offset_ball_lower R k l T Q delta1 0 a M L (e (pick j)) (F (pick j)) (f (pick j))
    (V (pick j)) (d_ (pick j)) (t_ (pick j)) (data (pick j)) p pr).
- by apply: nearW=> j; have [_ _ upper _] := counter (pick j).
- by apply: nearW=> j; have [_ _ _ excess] := counter (pick j).
Qed.

End MultilayerUniformHeightMass.
