(** Menne (2010), common compactness argument in 3.11 and
    3.12, pp. 385–388. Select the limiting graph of the offsets
    and a weak varifold limit. The limit is stationary, integral
    and tangent to the fixed comparison plane on the union of
    the limiting unit balls. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricClosedBalls CoveringFamilyUP MetricProductBackground CompactSupportFunctionUP MeasureAlmostUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardLocalVarifolds AllardAmbientOpenRestriction AllardCompactnessStatement
  AllardFirstVariationFunctional AllardExtendedLimits AllardWeakTopology.
From Menne2010 Require Import MultilayerStatements MultilayerOffsetGraph MultilayerOffsetCompactness
  MultilayerOffsetLimit MultilayerOffsetLimitBounds MultilayerWeakCompactness MultilayerLocalLimit
  MultilayerMovingBallMass ConeLowerBoundLimits WeakLimitFlatPlanes.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerNormalisedOffsetLimit.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation pi := (@grassmann_bundle_point R n k.+1).
Local Notation B x r := (@metric_open_ball R X x r).
Local Notation U F r := (\bigcup_(x in [set` F]) B x r).
Variable T : projection_grassmann R n k.+1.
Local Notation P := (set_val T : Hom E E).

Theorem menne_normalised_offset_stationary_limit (Q : nat) (s d M L : R)
    (F_ : nat -> {fset X}) (f_ : nat -> X -> X) (V_ : nat -> set GB -> \bar R)
    (d_ variation_ tilt_ : nat -> R) :
  0 <= s < 1 -> 0 <= M -> 0 <= L ->
  (fun j => (d_ j : R^o)) @ \oo --> (d:R^o) ->
  (forall j, F_ j != fset0 /\ (#|`F_ j| <= Q)%N) ->
  (forall j x, x \in F_ j -> mdist (0:X) x <= L /\ mdist (0:X) (f_ j x) <= L) ->
  (forall j x y, x \in F_ j -> y \in F_ j -> N (P (y-x)) <= s*N (y-x)) ->
  (forall j x y, x \in F_ j -> y \in F_ j -> N (P (f_ j y-f_ j x)) <= s*N (f_ j y-f_ j x)) ->
  (forall j x, x \in F_ j -> N (f_ j x-x) <= d_ j /\ P (f_ j x-x) = f_ j x-x) ->
  (forall j, is_integral_varifold (V_ j)) -> (forall j, (V_ j setT <= M%:E)%E) ->
  (forall j, (total_first_variation (V_ j) (U (F_ j) 1) <= (variation_ j)%:E)%E) ->
  (fun j => (variation_ j : R^o)) @ \oo --> (0:R^o) ->
  (fun j => (tilt_ j : R^o)) @ \oo --> (0:R^o) ->
  (forall j (g : GB -> R), compactly_supported_continuous_functions g -> (forall z, 0 <= g z <= 1) ->
    radon_value (V_ j) (fun z => g z * mdist T z.2) <= tilt_ j) ->
  exists (pick : nat -> nat) (F : {fset X}) (f : X -> X) (V : set GB -> \bar R),
    [ /\ [ /\ (forall j, (pick j < pick j.+1)%N), F != fset0 & (#|`F| <= Q)%N ],
      (forall e, 0 < e -> \forall j \near \oo,
        (forall x, x \in F_ (pick j) -> exists y, y \in F /\
          mdist x y <= e /\ mdist (f_ (pick j) x) (f y) <= e) /\
        (forall y, y \in F -> exists x, x \in F_ (pick j) /\
          mdist y x <= e /\ mdist (f y) (f_ (pick j) x) <= e)),
      [ /\ (forall x y, x \in F -> y \in F -> N (P (y-x)) <= s*N (y-x)) &
        (forall x, x \in F -> N (f x-x) <= d /\ P (f x-x) = f x-x) ],
      [ /\ is_varifold V, (V setT < +oo)%E,
        is_local_integral_varifold (@allard_ambient_open_restrict R n k.+1 (U F 1) V),
        is_stationary_in V (U F 1) &
        measure_almost_everywhere_on V (pi @^-1` U F 1) [set z : GB | z.2 = T] ] &
      [ /\ (forall A, open A -> (varifold_weight V A <= limn_einf (fun j => varifold_weight (V_ (pick j)) A))%E) &
        (forall A, compact A -> (limn_esup (fun j => varifold_weight (V_ (pick j)) A) <= varifold_weight V A)%E) ] ].
Proof.
move=> s_range M0 L0 d_converges centres bounded slope slope_f shifts integral mass
  variation variation_zero tilt_zero tilt_small.
have [s0 s1] := andP s_range.
pose c := Num.sqrt (1-s^+2).
have c0 : 0 < c by rewrite /c sqrtr_gt0 subr_gt0 expr_lt1 // ltW.
have graph_bound j x y : x \in F_ j -> y \in F_ j -> c * mdist (f_ j x) (f_ j y) <= mdist x y.
  move=> Fx Fy; rewrite metric_sym [mdist x y]metric_sym !inner_metric_distanceE.
  exact: (@menne_3_11_offset_graph_bounds R n k.+1 T s x y (f_ j x) (f_ j y)
    s_range (shifts j x Fx).2 (shifts j y Fy).2 (slope j x y Fx Fy) (slope_f j x y Fx Fy)).2.2.
have [phi [F [f [phi_inc nonempty_F cardinal_F graph_approx]]]] := @menne_3_11_offset_graph_compactness R n Q L c F_ f_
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
have [weak_lower weak_upper] := @menne_multilayer_weight_weak_bounds R n k.+1 V' V
  (fun j => (integral (pick j)).1) is_V tests.
have finite := le_lt_trans mass_V (ltry _).
by exists pick, F, f, V; split=> //; split.
Qed.

End MultilayerNormalisedOffsetLimit.
