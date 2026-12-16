(** Menne (2010), final argument of Lemma 3.11, pp. 385–386.
    Extract the offset graph and the varifold limit. The ball-union
    lower bound from 3.6 and the upper bound on the moving cone
    union pass to the stationary, flat and locally integral limit. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology normedtype realfun sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricClosedBalls CoveringFamilyUP EuclideanBallVolume EuclideanClosedBallCompact
  MetricProductBackground CompactSupportFunctionUP MeasureUP MeasureBasic MeasureAlmostUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardLocalVarifolds AllardFirstVariationFunctional AllardExtendedLimits AllardWeakTopology.
From Menne2010 Require Import MultilayerStatements MultilayerOffsetGraph MultilayerOffsetCompactness
  MultilayerOffsetLimit MultilayerOffsetLimitBounds MultilayerWeakCompactness MultilayerLocalLimit
  MultilayerMovingBallMass MultilayerMovingConeMass MultilayerLocalConeContradiction
  ConeLowerBoundLimits WeakLimitFlatPlanes.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerNormalisedOffsetSequence.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation pi := (@grassmann_bundle_point R n k.+1).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation B x r := (@metric_open_ball R X x r).
Local Notation U F r := (\bigcup_(x in [set` F]) B x r).
Variable T : projection_grassmann R n k.+1.
Local Notation P := (set_val T : Hom E E).
Local Notation cone s x z t := (@menne_cone_part R k.+1 l T s x z t).
Local Notation W F f s t := (\bigcup_(x in [set` F]) cone s x (f x) t).

Theorem menne_3_11_no_normalised_offset_sequence (Q : nat) (delta s d t M L : R)
    (F_ : nat -> {fset X}) (f_ : nat -> X -> X) (V_ : nat -> set GB -> \bar R)
    (d_ t_ variation_ tilt_ : nat -> R) :
  0 < delta < 1 -> 0 <= s < 1 -> 0 < t -> d+t <= 1 -> 0 <= M -> 0 <= L ->
  (fun j => (d_ j : R^o)) @ \oo --> (d:R^o) ->
  (fun j => (t_ j : R^o)) @ \oo --> (t:R^o) ->
  (forall j, F_ j != fset0 /\ (#|`F_ j| <= Q)%N) ->
  (forall j x, x \in F_ j -> mdist (0:X) x <= L /\ mdist (0:X) (f_ j x) <= L) ->
  (forall j x y, x \in F_ j -> y \in F_ j -> N (P (y-x)) <= s*N (y-x)) ->
  (forall j x y, x \in F_ j -> y \in F_ j -> N (P (f_ j y-f_ j x)) <= s*N (f_ j y-f_ j x)) ->
  (forall j x, x \in F_ j -> N (f_ j x-x) <= d_ j /\ P (f_ j x-x) = f_ j x-x) ->
  (forall j, is_integral_varifold (V_ j)) -> (forall j, (V_ j setT <= M%:E)%E) ->
  (forall p, 0 < p <= 1 -> \forall j \near \oo,
    (((Q%:R-delta) * omega * p^+k.+1)%:E <= varifold_weight (V_ j) (U (F_ j) p))%E) ->
  (\forall j \near \oo, (varifold_weight (V_ j) (W (F_ j) (f_ j) s (t_ j)) <=
    ((Q%:R-delta) * omega * (t_ j)^+k.+1)%:E)%E) ->
  (forall j, (total_first_variation (V_ j) (U (F_ j) 1) <= (variation_ j)%:E)%E) ->
  (fun j => (variation_ j : R^o)) @ \oo --> (0:R^o) ->
  (fun j => (tilt_ j : R^o)) @ \oo --> (0:R^o) ->
  (forall j (g : GB -> R), compactly_supported_continuous_functions g -> (forall z, 0 <= g z <= 1) ->
    radon_value (V_ j) (fun z => g z * mdist T z.2) <= tilt_ j) -> False.
Proof.
move=> delta_range s_range t0 dt M0 L0 d_converges t_converges centres bounded slope slope_f shifts integral mass
  lower upper variation variation_zero tilt_zero tilt_small.
have [s0 s1] := andP s_range.
pose c := Num.sqrt (1-s^+2).
have c0 : 0 < c by rewrite /c sqrtr_gt0 subr_gt0 expr_lt1 // ltW.
have graph_bound j x y : x \in F_ j -> y \in F_ j -> c * mdist (f_ j x) (f_ j y) <= mdist x y.
  move=> Fx Fy; rewrite metric_sym [mdist x y]metric_sym !inner_metric_distanceE.
  exact: (@menne_3_11_offset_graph_bounds R n k.+1 T s x y (f_ j x) (f_ j y)
    s_range (shifts j x Fx).2 (shifts j y Fy).2 (slope j x y Fx Fy) (slope_f j x y Fx Fy)).2.2.
have [phi [F [f [phi_inc _ _ graph_approx]]]] := @menne_3_11_offset_graph_compactness R n Q L c F_ f_
  L0 c0 (fun j => (centres j).1) (fun j => (centres j).2) bounded graph_bound.
have [psi [V [psi_inc is_V mass_V tests]]] := @menne_multilayer_bounded_mass_subsequence R n k.+1
  (fun j => V_ (phi j)) M M0 (fun j => (integral (phi j)).1) (fun j => mass (phi j)).
pose pick j := phi (psi j).
pose V' j := V_ (pick j).
pose F' j := F_ (pick j).
pose f' j := f_ (pick j).
pose U0 := U F 1.
have increasing j : (pick j < pick j.+1)%N.
  exact: (@homo_ltn nat phi (fun a b => (a<b)%N) (fun a b c ab bc => ltn_trans ab bc)
    phi_inc _ _ (psi_inc j)).
have pick_infty := menne_increasing_cvg increasing.
have graph_near e : 0 < e -> \forall j \near \oo,
  (forall x, x \in F' j -> exists y, y \in F /\ mdist x y <= e /\ mdist (f' j x) (f y) <= e) /\
  (forall y, y \in F -> exists x, x \in F' j /\ mdist y x <= e /\ mdist (f y) (f' j x) <= e).
  by move=> e0; exact: (@menne_increasing_cvg psi psi_inc _ (graph_approx e e0)).
have approach e : 0 < e -> \forall j \near \oo,
  (forall x, x \in F' j -> exists y, y \in F /\ mdist x y <= e) /\
  (forall y, y \in F -> exists x, x \in F' j /\ mdist y x <= e).
  move=> e0; apply: (filterS _ (graph_near e e0))=> j [from_live from_limit]; split.
  - move=> x Fx; have [y [Fy [close _]]] := from_live x Fx; by exists y.
  - move=> y Fy; have [x [Fx [close _]]] := from_limit y Fy; by exists x.
have slope_limit x y : x \in F -> y \in F -> N (P (y-x)) <= s*N (y-x).
  move=> Fx Fy.
  pose D := [set p : metric_product X X | N (P (p.2-p.1)) <= s*N (p.2-p.1)].
  have approximate e : 0 < e -> \forall j \near \oo,
      forall x, x \in F -> exists y, y \in F' j /\ mdist x y <= e.
    by move=> e0; apply: (filterS _ (approach e e0))=> j h; exact: h.2.
  have on_sequence j u v : u \in F' j -> v \in F' j -> D (u,v) := slope (pick j) u v.
  exact (@menne_3_11_closed_pairwise_bound R X (fun j => [set` F' j]) [set` F]
    D (@menne_multilayer_closed_transverse_slope R n P s) approximate on_sequence x y Fx Fy).
have offset_limit x : x \in F -> N (f x-x) <= d /\ P (f x-x) = f x-x.
  apply: (@menne_3_11_limit_offset_bound R n k.+1 T [set` F] f d (fun j => [set` F' j]) f'
    (fun j => d_ (pick j)) (cvg_comp pick (fun j => (d_ j : R^o)) pick_infty d_converges)
    (fun j => shifts (pick j)) _ x).
  by move=> e e0; apply: (filterS _ (graph_near e e0))=> j h; exact: h.2.
have open_U0 : open U0 by apply: bigcup_open=> x _; exact: metric_open_ball_open.
have on_U A K : compact K -> A `<=` K -> K `<=` U0 ->
    \forall j \near \oo, (total_first_variation (V' j) A <= (variation_ (pick j))%:E)%E.
  move=> compact_K A_K K_U.
  have contain := @menne_3_6_compact_moving_ball_containment R X F (fun j => [set` F' j]) approach K compact_K K_U.
  apply: (filterS _ contain)=> j K_in.
  exact: le_trans (total_first_variation_mono (V' j) (subset_trans A_K K_in)) (variation (pick j)).
have variation_sub := cvg_comp pick (fun j => (variation_ j : R^o)) pick_infty variation_zero.
have local_variation A K : open A -> compact K -> A `<=` K -> K `<=` U0 ->
    \forall j \near \oo, (total_first_variation (V' j) A <= 1)%E.
  move=> _ compact_K A_K K_U.
  have small := real_cvg_eventually_lt variation_sub (@ltr01 R).
  apply: (filterS2 _ _ (on_U A K compact_K A_K K_U) small)=> j bound_j small_j.
  apply: le_trans bound_j _.
  by change ((variation_ (pick j))%:E <= (1:R)%:E)%E; rewrite lee_fin ltW.
have integral_limit := @menne_multilayer_integral_local_limit R n k V' V M 1
  (leq_addr l k.+1) M0 ler01 (fun j => integral (pick j)) is_V tests (fun j => mass (pick j))
  U0 open_U0 local_variation.
have stationary := @menne_multilayer_stationary_local_limit R n k.+1 V' V (fun j => variation_ (pick j))
  U0 open_U0 is_V tests variation_sub (fun A K _ compact_K A_K K_U => on_U A K compact_K A_K K_U).
have flat : measure_almost_everywhere_on V (pi @^-1` U0) [set z : GB | z.2 = T].
  apply: (@menne_weak_limit_flat_planes_from_tests R k.+1 n T V' V U0 (fun j => tilt_ (pick j)) is_V open_U0 tests).
  - exact: (cvg_comp pick (fun j => (tilt_ j : R^o)) pick_infty tilt_zero).
  - by move=> j g test_g; exact: (tilt_small (pick j) g test_g.1 test_g.2.1).
have [measure_V radon_V] := allard_3_1 is_V.
have measure_j j := (allard_3_1 (integral (pick j)).1).1.
have [weak_lower weak_upper] := @menne_multilayer_weight_weak_bounds R n k.+1 V' V
  (fun j => (integral (pick j)).1) is_V tests.
pose g (p : R^o) : R^o := (Q%:R-delta) * omega * p^+k.+1.
have powers j : continuous (fun p : R^o => (p^+j : R^o)).
  elim: j=> [|j ih].
  - under eq_fun do rewrite expr0; exact: cst_continuous.
  - have -> : (fun p : R^o => (p^+j.+1 : R^o)) = (fun p : R^o => p * p^+j)
      by apply: funext=> p; rewrite exprS.
    move=> p; have identity : {for p, continuous (@id R^o)} by [].
    exact: (@continuousM R R^o _ _ p identity (ih p)).
have continuous_g : continuous g by move=> p; exact: cvgM (cvg_cst _) (powers k.+1 p).
have lower_limit p : 0 < p <= 1 -> ((g p)%:E <= varifold_weight V (U F p))%E.
  move=> bounds; apply: (@menne_3_6_moving_ball_union_lower_at_radius R X F (fun j => [set` F' j])
    (varifold_weight V) (fun j => varifold_weight (V' j)) (fun a r _ => @euclidean_closed_metric_ball_compact R n a r)
    measure_V radon_V measure_j weak_upper approach g p continuous_g bounds).
  by move=> q range_q; exact: (@menne_increasing_cvg pick increasing _ (lower q range_q)).
have radii := cvg_comp pick (fun j => (t_ j : R^o)) pick_infty t_converges.
have cap : (fun j => g (t_ (pick j))) @ \oo --> g t :=
  cvg_comp (fun j => (t_ (pick j) : R^o)) g radii (continuous_g t).
have upper_limit : (varifold_weight V (W F f s t) <= (g t)%:E)%E.
  apply: (@menne_3_11_moving_cone_union_upper R k.+1 l T s [set` F] f t (fun j => [set` F' j]) f'
    (fun j => t_ (pick j)) (fun j => g (t_ (pick j))) (g t) (varifold_weight V) (fun j => varifold_weight (V' j))
    s0 measure_V radon_V measure_j weak_lower radii cap _ (@menne_increasing_cvg pick increasing _ upper)).
  by move=> e e0; apply: (filterS _ (graph_near e e0))=> j h; exact: h.2.
have finite := le_lt_trans mass_V (ltry _).
exact: (@menne_3_11_local_cone_limit_contradiction R k.+1 l F f T V Q delta s d t
  (ltn0Sn k) delta_range s1 t0 dt is_V integral_limit finite slope_limit offset_limit stationary flat lower_limit upper_limit).
Qed.

End MultilayerNormalisedOffsetSequence.
