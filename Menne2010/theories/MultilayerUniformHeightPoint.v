(** Menne (2010), proof of Lemma 3.12(2), pp. 388–389.
    Extract the additional point together with the radii and use its
    positive mass and positive separation from the centres to obtain
    the contradiction at the stationary limit. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom
  MetricClosedBalls EuclideanBallVolume EuclideanClosedBallCompact FlatCompactnessFilters.
From Allard Require Import AllardGrassmann AllardVarifolds AllardExtendedLimits.
From Menne2010 Require Import MultilayerStatements MultilayerOffsetRadii MultilayerUniformOffsetSmallness
  MultilayerNormalisedHeightSequence ConeLowerBoundLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerUniformHeightPoint.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation K x r := (@metric_closed_ball R X x r).
Variables (T : projection_grassmann R n k.+1) (Q : nat) (delta1 delta2 s s' lambda a b r m M L : R).
Local Notation P := (set_val T : Hom E E).
Local Notation C F f t := (\bigcup_(x in [set` F]) @menne_cone_part R k.+1 l T s x (f x) t).
Local Notation Data := (@menne_3_11_normalised_data R k l T Q delta1 0 a M L).

Theorem menne_3_12_uniform_normalised_point :
  0 < delta1 < 1 -> 0 < delta2 <= 1 -> 0 <= s < 1 -> @menne_3_12_lambda R k.+1 delta2 s lambda ->
  s' < 1 -> 0 < a -> 0 < b -> 0 < r -> 0 < m -> 0 <= M -> 0 <= L ->
  exists epsilon : R, 0 < epsilon /\
  forall F f V d t y, Data epsilon F f V d t ->
    (varifold_weight V (C F f t) <= ((Q%:R+1-delta2)*omega*t^+k.+1)%:E)%E ->
    (exists x, x \in F /\ mdist x y <= lambda*t/2) ->
    (forall x, x \in F -> b <= mdist x y) ->
    (forall p, 0 < p < r -> ((m * p^+k.+1)%:E <= varifold_weight V (K y p))%E) ->
    exists2 x, x \in F & s'*N (y-x) <= N (P (y-x)).
Proof.
move=> delta1_range delta2_range s_range lambda_condition s'1 a0 b0 r0 m0 M0 L0.
have [/andP[lambda0 lambda1] _] := lambda_condition.
apply: contrapT=> failure.
pose e j : R := (j.+1%:R)^-1.
pose witness_type := ({fset X} * (X -> X) * (set GB -> \bar R) * R * R * X)%type.
have witness j : exists w : witness_type,
    let F := w.1.1.1.1.1 in let f := w.1.1.1.1.2 in let V := w.1.1.1.2 in
    let d := w.1.1.2 in let t := w.1.2 in let y := w.2 in
    [ /\ Data (e j) F f V d t,
      (varifold_weight V (C F f t) <= ((Q%:R+1-delta2)*omega*t^+k.+1)%:E)%E,
      (exists x, x \in F /\ mdist x y <= lambda*t/2),
      (forall x, x \in F -> b <= mdist x y /\ N (P (y-x)) <= s'*N (y-x)) &
      forall p, 0 < p < r -> ((m * p^+k.+1)%:E <= varifold_weight V (K y p))%E ].
  apply: contrapT=> absent; apply: failure.
  exists (e j); split; first by rewrite /e invr_gt0 ltr0n.
  move=> F f V d t y data cone closest separated masses; apply: contrapT=> outside; apply: absent.
  exists (F,f,V,d,t,y); split=> // x Fx; split; first exact: separated.
  rewrite leNgt; apply/negP=> exceeds; apply: outside.
  by exists x; [exact: Fx | exact: ltW exceeds].
have [w counter] := choice witness.
pose F j := (w j).1.1.1.1.1.
pose f j := (w j).1.1.1.1.2.
pose V j := (w j).1.1.1.2.
pose d_ j := (w j).1.1.2.
pose t_ j := (w j).1.2.
pose y_ j := (w j).2.
have data j : Data (e j) (F j) (f j) (V j) (d_ j) (t_ j) by have [valid _ _ _ _] := counter j.
have t_bounds j : a <= t_ j <= 1 := offset_target_bounds (data j).
have point_bound j : K (0:X) (L+1) (y_ j).
  have [_ _ [x [Fx close]] _ _] := counter j.
  have near_zero := (offset_centres_bounded (data j) Fx).1.
  have triangle := metric_triangle (0:X) x (y_ j).
  have t1 := (andP (t_bounds j)).2.
  have scaled := @ler_wpM2l R lambda (ltW lambda0) _ _ t1.
  rewrite mulr1 in scaled.
  have below_one : lambda*t_ j/2 <= 1.
    rewrite ler_pdivrMr ?ltr0n // mul1r.
    exact: le_trans scaled (le_trans (ltW lambda1) (ltW (ltr1n R 2))).
  change (is_true (mdist (0:X) (y_ j) <= L+1)).
  exact: le_trans triangle (lerD near_zero (le_trans close below_one)).
have [psi [d [t [increasing t0 sum_radii d_lim t_lim]]]] := @menne_3_11_offset_radii_subsequence R a d_ t_ a0
  t_bounds (fun j => offset_radius_sum (data j)).
have [phi [y [increasing_phi y_in y_lim]]] := @metric_compact_sequence_member R X (K (0:X) (L+1))
  (fun j => y_ (psi j)) (@euclidean_closed_metric_ball_compact R n 0 (L+1)) (fun j => point_bound (psi j)).
pose pick j := psi (phi j).
have infty_phi := menne_increasing_cvg increasing_phi.
have infty_pick : pick @ \oo --> \oo := cvg_comp phi psi infty_phi (menne_increasing_cvg increasing).
have ds := cvg_comp phi (fun j => (d_ (psi j) : R^o)) infty_phi d_lim.
have ts := cvg_comp phi (fun j => (t_ (psi j) : R^o)) infty_phi t_lim.
have es : (fun j => (e (pick j) : R^o)) @ \oo --> (0:R^o) := cvg_comp pick (fun j => (e j : R^o)) infty_pick (@cvg_harmonic R).
have t1 : t <= 1.
  have eventually_upper : \forall j \near \oo, t_ (pick j) <= 1 by apply: nearW=> j; exact: (andP (t_bounds (pick j))).2.
  exact: (ler_cvg_to ts (cvg_cst _) eventually_upper).
have centre_fixed j x y0 : x \in F j -> y0 \in F j -> P (y0-x) = 0.
  move=> Fx Fy; have bound := offset_centre_slope (data j) Fx Fy.
  apply/eqP; rewrite -(inner_norm_eq0 IP) eq_le (inner_norm_nonnegative IP) andbT.
  by move: bound; rewrite mul0r.
have offset_fixed j x y0 : x \in F j -> y0 \in F j -> P (f j y0-f j x) = 0.
  move=> Fx Fy; have bound := offset_image_slope (data j) Fx Fy.
  apply/eqP; rewrite -(inner_norm_eq0 IP) eq_le (inner_norm_nonnegative IP) andbT.
  by move: bound; rewrite mul0r.
apply: (@menne_3_12_no_normalised_height_point_sequence R k l T Q delta1 delta2 s s' d t lambda M L
  (fun j => F (pick j)) (fun j => f (pick j)) (fun j => V (pick j))
  (fun j => d_ (pick j)) (fun j => t_ (pick j)) (fun j => e (pick j)) (fun j => e (pick j)) b r y (fun j => y_ (pick j))
  delta1_range delta2_range s_range lambda_condition (andb_true_intro (conj t0 t1)) (ltac:(by rewrite sum_radii)) M0 L0 ds ts).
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
- by apply: nearW=> j; have [_ upper _ _ _] := counter (pick j).
- exact: s'1.
- exact: b0.
- exact: r0.
- exact: y_lim.
- by move=> j; have [_ _ closest _ _] := counter (pick j).
- by move=> j; have [_ _ _ failed _] := counter (pick j).
- move=> p pr; exists (m * p^+k.+1); split; first exact: mulr_gt0 m0 (exprn_gt0 _ (andP pr).1).
  by apply: nearW=> j; have [_ _ _ _ masses] := counter (pick j); exact: masses p pr.
Qed.

End MultilayerUniformHeightPoint.
