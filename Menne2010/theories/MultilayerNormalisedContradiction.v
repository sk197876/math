(** Menne (2010), proof of Lemma 3.6, pp. 382–383. Starting
    with the normalised sequence whose centres have been relocated
    into a common ball, pass to the Hausdorff limit of the centres
    and the weak limit of the varifolds. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom DualMapHaarMeasure MetricClosedBalls CoveringFamilyUP EuclideanBallVolume EuclideanClosedBallCompact
  MetricProductBackground MetricSubsetBackground CompactSupportFunctionUP CompactOpenContentUP
  MeasureUP MeasureBasic MeasureAlmostUP
  MeasureSubsetIntegral SummableRealFunctionUP
  ExtendedRealOrderLimit.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardLocalVarifolds AllardFirstVariationFunctional AllardExtendedLimits AllardWeakTopology.
From Menne2010 Require Import MultilayerCentreCompactness MultilayerWeakCompactness
  MultilayerMovingBallMass MultilayerOffsetLimit MultilayerLocalLimit MultilayerLocalContradiction
  ConeLowerBoundLimits WeakLimitFlatPlanes.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerNormalisedContradiction.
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

Theorem menne_3_6_no_normalised_multilayer_sequence (Q : nat) (delta s L : R)
    (F_ : nat -> {fset X}) (V_ : nat -> set GB -> \bar R) (variation_ : nat -> R) :
  0 < delta -> s < 1 -> 0 <= L -> 0 <= (Q%:R-delta)*omega ->
  (forall j, F_ j != fset0 /\ (#|` F_ j | <= Q)%N /\ [set` F_ j] `<=` metric_closed_ball (0:X) L) ->
  (forall j x y, x \in F_ j -> y \in F_ j -> N (P (y-x)) <= s*N (y-x)) ->
  (forall j, is_integral_varifold (V_ j)) ->
  (forall j, (V_ j setT <= ((Q%:R-delta)*omega)%:E)%E) ->
  (forall p, 0 < p <= 1 -> \forall j \near \oo,
    (((Q%:R-1+delta/2) * omega * p^+k.+1)%:E <= varifold_weight (V_ j) (U (F_ j) p))%E) ->
  (forall j, (total_first_variation (V_ j) (U (F_ j) 1) <= (variation_ j)%:E)%E) ->
  (fun j => (variation_ j : R^o)) @ \oo --> (0:R^o) ->
  (exists c : nat -> R,
    (fun j => (c j : R^o)) @ \oo --> (0:R^o) /\
    forall j (f : GB -> R), compactly_supported_continuous_functions f -> (forall z, 0 <= f z <= 1) ->
      radon_value (V_ j) (fun z => f z * mdist T z.2) <= c j) ->
  False.
Proof.
move=> delta0 s1 L0 mass0 centres slope integral mass lower variation variation_zero [c [zero_c tilt_small]].
have compact_balls (a : X) (r : R) (_ : 0 <= r) := @euclidean_closed_metric_ball_compact R n a r.
have [phi [F [phi_inc _ _ _ approx]]] := @menne_3_6_centre_set_compactness R X (0:X) L Q F_
  compact_balls L0 (fun j => (centres j).1) (fun j => (centres j).2.1) (fun j => (centres j).2.2).
have [psi [V [psi_inc is_V mass_V tests]]] := @menne_multilayer_bounded_mass_subsequence R n k.+1
  (fun j => V_ (phi j)) ((Q%:R-delta)*omega) mass0 (fun j => (integral (phi j)).1) (fun j => mass (phi j)).
pose pick j := phi (psi j).
pose W_ j := V_ (pick j).
pose F' j := F_ (pick j).
pose b j := variation_ (pick j).
pose U0 := U F 1.
have increasing j : (pick j < pick j.+1)%N.
  exact: (@homo_ltn nat phi (fun a c => (a<c)%N) (fun a c d ac cd => ltn_trans ac cd)
    phi_inc _ _ (psi_inc j)).
have subsequence := menne_increasing_cvg increasing.
have approach e : 0 < e -> \forall j \near \oo,
  (forall x, x \in F' j -> exists y, y \in F /\ mdist x y <= e) /\
  (forall y, y \in F -> exists x, x \in F' j /\ mdist y x <= e).
  move=> e0.
  have [J _ eventually] := approx e e0.
  have after_J : \forall j \near \oo, (J <= j)%N by exists J.
  have tail : \forall j \near \oo, (J <= psi j)%N.
    exact: (@menne_increasing_cvg psi psi_inc [set j | (J <= j)%N] after_J).
  by apply: filterS tail=> j bound; exact: eventually _ bound.
have open_U0 : open U0 by apply: bigcup_open=> x _; exact: metric_open_ball_open.
have contain K : compact K -> K `<=` U0 -> \forall j \near \oo, K `<=` U (F' j) 1.
  exact: (@menne_3_6_compact_moving_ball_containment R X F (fun j => [set` F' j]) approach K).
have on_U A K : compact K -> A `<=` K -> K `<=` U0 ->
    \forall j \near \oo, (total_first_variation (W_ j) A <= (b j)%:E)%E.
  move=> compact_K B_K K_U.
  apply: (filterS _ (contain K compact_K K_U))=> j K_in.
  exact: le_trans (total_first_variation_mono (W_ j) (subset_trans B_K K_in)) (variation (pick j)).
have b_zero : (fun j => (b j : R^o)) @ \oo --> (0:R^o).
  exact: (cvg_comp pick (fun j => (variation_ j : R^o)) subsequence variation_zero).
have local_variation A K : open A -> compact K -> A `<=` K -> K `<=` U0 ->
    \forall j \near \oo, (total_first_variation (W_ j) A <= 1)%E.
  move=> _ compact_K B_K K_U.
  have small := real_cvg_eventually_lt b_zero (@ltr01 R).
  apply: (filterS2 _ _ (on_U A K compact_K B_K K_U) small)=> j bound_j small_j.
  apply: le_trans bound_j _.
  by change ((b j)%:E <= (1:R)%:E)%E; rewrite lee_fin ltW.
have integral_limit := @menne_multilayer_integral_local_limit R n k W_ V ((Q%:R-delta)*omega) 1
  (leq_addr l k.+1) mass0 ler01 (fun j => integral (pick j)) is_V tests (fun j => mass (pick j))
  U0 open_U0 local_variation.
have stationary := @menne_multilayer_stationary_local_limit R n k.+1 W_ V b U0 open_U0 is_V tests b_zero
  (fun A K _ compact_K B_K K_U => on_U A K compact_K B_K K_U).
have flat : measure_almost_everywhere_on V (pi @^-1` U0) [set z : GB | z.2 = T].
  apply: (@menne_weak_limit_flat_planes_from_tests R k.+1 n T W_ V U0 (fun j => c (pick j)) is_V open_U0 tests).
  - exact: (cvg_comp pick (fun j => (c j : R^o)) subsequence zero_c).
  - move=> j f test_f; exact: (tilt_small (pick j) f test_f.1 test_f.2.1).
have limit_slopes x y : x \in F -> y \in F -> N (P (y-x)) <= s*N (y-x).
  move=> Fx Fy.
  pose D := [set p : metric_product X X | N (P (p.2-p.1)) <= s*N (p.2-p.1)].
  have approximate e : 0 < e -> \forall j \near \oo,
      forall x, x \in F -> exists y, y \in F' j /\ mdist x y <= e.
    by move=> e0; apply: (filterS _ (approach e e0))=> j h; exact: h.2.
  have bound j u v : u \in F' j -> v \in F' j -> D (u,v) := slope (pick j) u v.
  have closed_D : closed D := @menne_multilayer_closed_transverse_slope R n P s.
  exact (@menne_3_11_closed_pairwise_bound R X (fun j => [set` F' j]) [set` F]
    D closed_D approximate bound x y Fx Fy).
have [measure_V radon_V] := allard_3_1 is_V.
have measure_j j := (allard_3_1 (integral (pick j)).1).1.
have [weak_lower weak_upper] := @menne_multilayer_weight_weak_bounds R n k.+1 W_ V
  (fun j => (integral (pick j)).1) is_V tests.
pose g (p : R^o) : R^o := (Q%:R-1+delta/2) * omega * p^+k.+1.
have powers j : continuous (fun p : R^o => (p^+j : R^o)).
  elim: j=> [|j ih].
  - under eq_fun do rewrite expr0; exact: cst_continuous.
  - have -> : (fun p : R^o => (p^+j.+1 : R^o)) = (fun p : R^o => p * p^+j)
      by apply: funext=> p; rewrite exprS.
    move=> p; have identity : {for p, continuous (@id R^o)} by [].
    exact: (@continuousM R R^o _ _ p identity (ih p)).
have continuous_g : continuous g by move=> p; exact: cvgM (cvg_cst _) (powers k.+1 p).
have lower_limit p : 0 < p <= 1 -> ((g p)%:E <= varifold_weight V (U F p))%E.
  move=> radius_bounds; apply: (@menne_3_6_moving_ball_union_lower_at_radius R X F (fun j => [set` F' j])
    (varifold_weight V) (fun j => varifold_weight (W_ j)) compact_balls measure_V radon_V measure_j
    weak_upper approach g p continuous_g radius_bounds).
  by move=> q bounds; exact: (@menne_increasing_cvg pick increasing _ (lower q bounds)).
have upper_limit : (varifold_weight V U0 <= ((Q%:R-delta)*omega)%:E)%E.
  rewrite varifold_weightE; exact: le_trans (measure_mono (varifold_measure is_V) (subsetT _)) mass_V.
have finite := le_lt_trans mass_V (ltry _).
exact: (@menne_3_6_local_stationary_limit_contradiction R k.+1 l F T V Q delta s
  (ltn0Sn k) delta0 s1 is_V integral_limit finite limit_slopes stationary flat lower_limit upper_limit).
Qed.

End MultilayerNormalisedContradiction.
