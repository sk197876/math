(** Menne (2010), proof of Lemma 3.12(1), pp. 387–388.
    A normalised sequence violating the upper closed-ball mass
    estimate would give a stationary limit with the same excess.
    The parallel-layer argument gives its exact mass and rules
    out that excess. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets functions reals ereal
  topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom EuclideanBallVolume EuclideanClosedBallCompact MetricClosedBalls MetricDensities CoveringFamilyUP CompactSupportFunctionUP MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardLocalVarifolds AllardFirstVariationFunctional AllardExtendedLimits AllardWeakTopology.
From Menne2010 Require Import MultilayerStatements MultilayerNormalisedOffsetLimit MultilayerLocalStationaryExtension
  MultilayerMovingBallMass MultilayerMovingConeMass MultilayerMovingClosedBalls MultilayerStationaryHeightConclusions
  MultilayerHeightPointLimit ConeLowerBoundLimits.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerNormalisedHeightSequence.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation B x r := (@metric_open_ball R X x r).
Local Notation K x r := (@metric_closed_ball R X x r).
Local Notation U F r := (\bigcup_(x in [set` F]) B x r).
Local Notation W F r := (\bigcup_(x in [set` F]) K x r).
Variable T : projection_grassmann R n k.+1.
Local Notation P := (set_val T : Hom E E).
Local Notation C F f s t := (\bigcup_(x in [set` F]) @menne_cone_part R k.+1 l T s x (f x) t).

Theorem menne_3_12_normalised_height_limit (Q : nat) (delta1 delta2 s d t lambda M L : R)
    (F_ : nat -> {fset X}) (f_ : nat -> X -> X) (V_ : nat -> set GB -> \bar R)
    (d_ t_ variation_ tilt_ : nat -> R) :
  0 < delta1 < 1 -> 0 < delta2 <= 1 -> 0 <= s < 1 ->
  @menne_3_12_lambda R k.+1 delta2 s lambda -> 0 < t <= 1 -> d+t <= 1 -> 0 <= M -> 0 <= L ->
  (fun j => (d_ j : R^o)) @ \oo --> (d:R^o) ->
  (fun j => (t_ j : R^o)) @ \oo --> (t:R^o) ->
  (forall j, F_ j != fset0 /\ (#|`F_ j| <= Q)%N) ->
  (forall j x, x \in F_ j -> mdist (0:X) x <= L /\ mdist (0:X) (f_ j x) <= L) ->
  (forall j x y, x \in F_ j -> y \in F_ j -> P (y-x) = 0) ->
  (forall j x y, x \in F_ j -> y \in F_ j -> P (f_ j y-f_ j x) = 0) ->
  (forall j x, x \in F_ j -> N (f_ j x-x) <= d_ j /\ P (f_ j x-x) = f_ j x-x) ->
  (forall j, is_integral_varifold (V_ j)) -> (forall j, (V_ j setT <= M%:E)%E) ->
  (forall j, (total_first_variation (V_ j) (U (F_ j) 1) <= (variation_ j)%:E)%E) ->
  (fun j => (variation_ j : R^o)) @ \oo --> (0:R^o) ->
  (fun j => (tilt_ j : R^o)) @ \oo --> (0:R^o) ->
  (forall j (g : GB -> R), compactly_supported_continuous_functions g -> (forall z, 0 <= g z <= 1) ->
    radon_value (V_ j) (fun z => g z * mdist T z.2) <= tilt_ j) ->
  (forall p, 0 < p <= 1 -> \forall j \near \oo,
    (((Q%:R-delta1)*omega * p^+k.+1)%:E <= varifold_weight (V_ j) (U (F_ j) p))%E) ->
  (\forall j \near \oo, (varifold_weight (V_ j) (C (F_ j) (f_ j) s (t_ j)) <=
    ((Q%:R+1-delta2)*omega*(t_ j)^+k.+1)%:E)%E) ->
  exists (pick : nat -> nat) (F : {fset X}) (V V0 : set GB -> \bar R),
    [ /\ (forall j, (pick j < pick j.+1)%N), F != fset0,
      [ /\ is_varifold V, is_integral_varifold V0 &
        forall A, compact A -> (limn_esup (fun j => varifold_weight (V_ (pick j)) A) <= varifold_weight V A)%E ],
      (forall e, 0 < e -> \forall j \near \oo,
        (forall x, x \in F_ (pick j) -> exists y, y \in F /\ mdist x y <= e) /\
        (forall y, y \in F -> exists x, x \in F_ (pick j) /\ mdist y x <= e)) &
      [ /\ (forall A : set X, A `<=` U F 1 -> varifold_weight V0 A = varifold_weight V A),
        (forall tau, 0 < tau <= lambda*t -> varifold_weight V0 (W F tau) = (Q%:R*(omega*tau^+k.+1))%:E) &
        forall y, U F (lambda*t) y -> measure_support (varifold_weight V0) y ->
          exists x, x \in F /\ P (y-x) = y-x ] ].
Proof.
move=> delt1 delt2 s_range lambda_condition t_range dt M0 L0 d_lim t_lim centres bounded
  fixed_centres fixed_offsets shifts integral mass variation variation_zero tilt_zero tilt_small lower upper.
have zero_slope j x y : x \in F_ j -> y \in F_ j -> N (P (y-x)) <= 0*N (y-x).
  by move=> Fx Fy; rewrite (fixed_centres j x y Fx Fy) inner_norm0 mul0r.
have zero_offsets j x y : x \in F_ j -> y \in F_ j -> N (P (f_ j y-f_ j x)) <= 0*N (f_ j y-f_ j x).
  by move=> Fx Fy; rewrite (fixed_offsets j x y Fx Fy) inner_norm0 mul0r.
have [pick [F [f [V [[increasing F_nonempty F_card] graph_near [slopes offsets]
    [is_V finite_V integral_V stationary_V plane_V] [weak_lower weak_upper]]]]]] :=
  @menne_normalised_offset_stationary_limit R k l T Q 0 d M L F_ f_ V_ d_ variation_ tilt_
    (andb_true_intro (conj (lexx (0:R)) ltr01)) M0 L0 d_lim centres bounded zero_slope zero_offsets shifts
    integral mass variation variation_zero tilt_zero tilt_small.
pose F' j := F_ (pick j).
pose f' j := f_ (pick j).
pose V' j := V_ (pick j).
have pick_infty := menne_increasing_cvg increasing.
have approach e : 0 < e -> \forall j \near \oo,
    (forall x, x \in F' j -> exists y, y \in F /\ mdist x y <= e) /\
    (forall y, y \in F -> exists x, x \in F' j /\ mdist y x <= e).
  move=> e0; apply: (filterS _ (graph_near e e0))=> j [from_live from_limit]; split.
  - move=> x Fx; have [y [Fy [close _]]] := from_live x Fx; by exists y.
  - move=> y Fy; have [x [Fx [close _]]] := from_limit y Fy; by exists x.
have same_projection x y : x \in F -> y \in F -> P (y-x) = 0.
  move=> Fx Fy; have comparison := slopes x y Fx Fy.
  apply/eqP; rewrite -(inner_norm_eq0 IP) eq_le (inner_norm_nonnegative IP) andbT.
  by rewrite mul0r in comparison.
have [measure_V radon_V] := allard_3_1 is_V.
have measure_j j := (allard_3_1 (integral (pick j)).1).1.
have compact_balls x r (_ : 0 <= r) := @euclidean_closed_metric_ball_compact R n x r.
have powers j : continuous (fun p : R^o => (p^+j : R^o)).
  elim: j=> [|j ih].
  - under eq_fun do rewrite expr0; exact: cst_continuous.
  - have -> : (fun p : R^o => (p^+j.+1 : R^o)) = (fun p : R^o => p * p^+j)
      by apply: funext=> p; rewrite exprS.
    move=> p; have identity : {for p, continuous (@id R^o)} by [].
    exact: (@continuousM R R^o _ _ p identity (ih p)).
pose g c (p : R^o) : R^o := c*omega * p^+k.+1.
have continuous_g c : continuous (g c) by move=> p; exact: cvgM (cvg_cst _) (powers k.+1 p).
have lower_limit p : 0 < p <= 1 -> (((Q%:R-delta1)*omega * p^+k.+1)%:E <= varifold_weight V (U F p))%E.
  move=> p_range; apply: (@menne_3_6_moving_ball_union_lower_at_radius R X F (fun j => [set` F' j])
    (varifold_weight V) (fun j => varifold_weight (V' j)) compact_balls measure_V radon_V measure_j
    weak_upper approach (g (Q%:R-delta1)) p (continuous_g _) p_range).
  by move=> a ar; exact: (@menne_increasing_cvg pick increasing _ (lower a ar)).
have radii := cvg_comp pick (fun j => (t_ j : R^o)) pick_infty t_lim.
have upper_limit : (varifold_weight V (C F f s t) <= ((Q%:R+1-delta2)*omega*t^+k.+1)%:E)%E.
  have cap := cvg_comp (fun j => (t_ (pick j) : R^o)) (g (Q%:R+1-delta2)) radii (continuous_g _ t).
  apply: (@menne_3_11_moving_cone_union_upper R k.+1 l T s [set` F] f t (fun j => [set` F' j]) f'
    (fun j => t_ (pick j)) (fun j => g (Q%:R+1-delta2) (t_ (pick j))) (g (Q%:R+1-delta2) t)
    (varifold_weight V) (fun j => varifold_weight (V' j)) (andP s_range).1 measure_V radon_V measure_j
    weak_lower radii cap _ (@menne_increasing_cvg pick increasing _ upper)).
  by move=> e e0; apply: (filterS _ (graph_near e e0))=> j hp; exact: hp.2.
have [V0 [integral_0 agrees stationary_0]] := @menne_3_12_stationary_limit_extension R k.+1 l T F V is_V integral_V
  finite_V stationary_V plane_V.
have inner_inside p : p <= 1 -> U F p `<=` U F 1.
  by move=> p1 y [x Fx close]; exists x=> //; exact: lt_le_trans close p1.
have cone_inside : C F f s t `<=` U F 1.
  move=> y [x Fx [close _]]; exists x=> //.
  have displacement : mdist x (f x) <= d by rewrite metric_sym inner_metric_distanceE; exact: (offsets x Fx).1.
  have bound := metric_triangle x (f x) y.
  change (is_true (mdist x y < 1)); lra.
have [exact_mass confines] := @menne_3_12_stationary_height_conclusions R k.+1 l T V0 F f Q delta1 delta2 s d t lambda
  (ltn0Sn k) delt1 delt2 s_range lambda_condition t_range dt integral_0 same_projection offsets stationary_0
  (fun p p_range => ltac:(rewrite (@agrees _ (inner_inside p (andP p_range).2)); exact: lower_limit p p_range))
  (ltac:(by rewrite (@agrees _ cone_inside))).
by exists pick, F, V, V0; split=> //; split.
Qed.

Theorem menne_3_12_no_normalised_height_mass_sequence (Q : nat) (delta1 delta2 s d t tau lambda M L : R)
    (F_ : nat -> {fset X}) (f_ : nat -> X -> X) (V_ : nat -> set GB -> \bar R)
    (d_ t_ tau_ variation_ tilt_ : nat -> R) :
  0 < delta1 < 1 -> 0 < delta2 <= 1 -> 0 <= s < 1 ->
  @menne_3_12_lambda R k.+1 delta2 s lambda -> 0 < t <= 1 -> d+t <= 1 -> 0 < tau <= lambda*t -> 0 <= M -> 0 <= L ->
  (fun j => (d_ j : R^o)) @ \oo --> (d:R^o) ->
  (fun j => (t_ j : R^o)) @ \oo --> (t:R^o) ->
  (fun j => (tau_ j : R^o)) @ \oo --> (tau:R^o) ->
  (forall j, F_ j != fset0 /\ (#|`F_ j| <= Q)%N) ->
  (forall j x, x \in F_ j -> mdist (0:X) x <= L /\ mdist (0:X) (f_ j x) <= L) ->
  (forall j x y, x \in F_ j -> y \in F_ j -> P (y-x) = 0) ->
  (forall j x y, x \in F_ j -> y \in F_ j -> P (f_ j y-f_ j x) = 0) ->
  (forall j x, x \in F_ j -> N (f_ j x-x) <= d_ j /\ P (f_ j x-x) = f_ j x-x) ->
  (forall j, is_integral_varifold (V_ j)) -> (forall j, (V_ j setT <= M%:E)%E) ->
  (forall j, (total_first_variation (V_ j) (U (F_ j) 1) <= (variation_ j)%:E)%E) ->
  (fun j => (variation_ j : R^o)) @ \oo --> (0:R^o) ->
  (fun j => (tilt_ j : R^o)) @ \oo --> (0:R^o) ->
  (forall j (g : GB -> R), compactly_supported_continuous_functions g -> (forall z, 0 <= g z <= 1) ->
    radon_value (V_ j) (fun z => g z * mdist T z.2) <= tilt_ j) ->
  (forall p, 0 < p <= 1 -> \forall j \near \oo,
    (((Q%:R-delta1)*omega * p^+k.+1)%:E <= varifold_weight (V_ j) (U (F_ j) p))%E) ->
  (\forall j \near \oo, (varifold_weight (V_ j) (C (F_ j) (f_ j) s (t_ j)) <=
    ((Q%:R+1-delta2)*omega*(t_ j)^+k.+1)%:E)%E) ->
  (\forall j \near \oo, (((Q%:R+delta1)*omega*(tau_ j)^+k.+1)%:E <=
    varifold_weight (V_ j) (W (F_ j) (tau_ j)))%E) -> False.
Proof.
move=> delt1 delt2 s_range lambda_condition t_range dt tau_range M0 L0 d_lim t_lim tau_lim centres bounded
  fixed_centres fixed_offsets shifts integral mass variation variation_zero tilt_zero tilt_small lower upper excess.
have [pick [F [V [V0 [increasing F_nonempty [is_V _ weak_upper] approach [agrees exact_mass _]]]]]] :=
  @menne_3_12_normalised_height_limit Q delta1 delta2 s d t lambda M L F_ f_ V_ d_ t_ variation_ tilt_
    delt1 delt2 s_range lambda_condition t_range dt M0 L0 d_lim t_lim centres bounded fixed_centres fixed_offsets
    shifts integral mass variation variation_zero tilt_zero tilt_small lower upper.
have [measure_V radon_V] := allard_3_1 is_V.
have measure_j j := (allard_3_1 (integral (pick j)).1).1.
have compact_balls x r (_ : 0 <= r) := @euclidean_closed_metric_ball_compact R n x r.
have increasing_infty := menne_increasing_cvg increasing.
have cover_radii := cvg_comp pick (fun j => (tau_ j : R^o)) increasing_infty tau_lim.
pose c := (Q%:R+delta1)*omega.
pose g (p : R^o) : R^o := c * p^+k.+1.
have powers j : continuous (fun p : R^o => (p^+j : R^o)).
  elim: j=> [|j ih].
  - under eq_fun do rewrite expr0; exact: cst_continuous.
  - have -> : (fun p : R^o => (p^+j.+1 : R^o)) = (fun p : R^o => p * p^+j)
      by apply: funext=> p; rewrite exprS.
    move=> p; have identity : {for p, continuous (@id R^o)} by [].
    exact: (@continuousM R R^o _ _ p identity (ih p)).
have continuous_g : continuous g by move=> p; exact: cvgM (cvg_cst _) (powers k.+1 p).
have excess_limit : (((Q%:R+delta1)*omega*tau^+k.+1)%:E <= varifold_weight V (W F tau))%E.
  have cap := cvg_comp (fun j => (tau_ (pick j) : R^o)) g cover_radii (continuous_g tau).
  apply: (@menne_3_12_moving_closed_union_lower R X F (varifold_weight V) (fun j => varifold_weight (V_ (pick j)))
    compact_balls measure_V radon_V (fun j => [set` F_ (pick j)]) (fun j => tau_ (pick j))
    (fun j => g (tau_ (pick j))) tau (g tau) F_nonempty
    (ltW (andP tau_range).1) measure_j weak_upper cover_radii cap _ (@menne_increasing_cvg pick increasing _ excess)).
  by move=> e e0; apply: (filterS _ (approach e e0))=> j hp; exact: hp.1.
have [/andP[lambda0 lambda1] _] := lambda_condition.
have t0 := (andP t_range).1.
have tau1 : tau < 1.
  have lambda_t : lambda*t < t by rewrite -{2}(mul1r t) ltr_pM2r.
  exact: le_lt_trans (andP tau_range).2 (lt_le_trans lambda_t (andP t_range).2).
have closed_inside : W F tau `<=` U F 1.
  by move=> y [x Fx close]; exists x=> //; exact: le_lt_trans close tau1.
rewrite -(@agrees _ closed_inside) (exact_mass tau tau_range) -mulrA lee_fin in excess_limit.
have volume0 := @metric_ball_density_denominator_positive R k.+1 tau (andP tau_range).1.
by move: excess_limit; rewrite (ler_pM2r volume0) gerDl leNgt (andP delt1).1.
Qed.

Theorem menne_3_12_no_normalised_height_point_sequence (Q : nat) (delta1 delta2 s s' d t lambda M L : R)
    (F_ : nat -> {fset X}) (f_ : nat -> X -> X) (V_ : nat -> set GB -> \bar R)
    (d_ t_ variation_ tilt_ : nat -> R) (a r : R) (xi : X) (xi_ : nat -> X) :
  0 < delta1 < 1 -> 0 < delta2 <= 1 -> 0 <= s < 1 ->
  @menne_3_12_lambda R k.+1 delta2 s lambda -> 0 < t <= 1 -> d+t <= 1 -> 0 <= M -> 0 <= L ->
  (fun j => (d_ j : R^o)) @ \oo --> (d:R^o) ->
  (fun j => (t_ j : R^o)) @ \oo --> (t:R^o) ->
  (forall j, F_ j != fset0 /\ (#|`F_ j| <= Q)%N) ->
  (forall j x, x \in F_ j -> mdist (0:X) x <= L /\ mdist (0:X) (f_ j x) <= L) ->
  (forall j x y, x \in F_ j -> y \in F_ j -> P (y-x) = 0) ->
  (forall j x y, x \in F_ j -> y \in F_ j -> P (f_ j y-f_ j x) = 0) ->
  (forall j x, x \in F_ j -> N (f_ j x-x) <= d_ j /\ P (f_ j x-x) = f_ j x-x) ->
  (forall j, is_integral_varifold (V_ j)) -> (forall j, (V_ j setT <= M%:E)%E) ->
  (forall j, (total_first_variation (V_ j) (U (F_ j) 1) <= (variation_ j)%:E)%E) ->
  (fun j => (variation_ j : R^o)) @ \oo --> (0:R^o) ->
  (fun j => (tilt_ j : R^o)) @ \oo --> (0:R^o) ->
  (forall j (g : GB -> R), compactly_supported_continuous_functions g -> (forall z, 0 <= g z <= 1) ->
    radon_value (V_ j) (fun z => g z * mdist T z.2) <= tilt_ j) ->
  (forall p, 0 < p <= 1 -> \forall j \near \oo,
    (((Q%:R-delta1)*omega * p^+k.+1)%:E <= varifold_weight (V_ j) (U (F_ j) p))%E) ->
  (\forall j \near \oo, (varifold_weight (V_ j) (C (F_ j) (f_ j) s (t_ j)) <=
    ((Q%:R+1-delta2)*omega*(t_ j)^+k.+1)%:E)%E) ->
  s' < 1 -> 0 < a -> 0 < r -> xi_ @ \oo --> xi ->
  (forall j, exists x, x \in F_ j /\ mdist x (xi_ j) <= lambda*(t_ j)/2) ->
  (forall j x, x \in F_ j -> a <= mdist x (xi_ j) /\ N (P (xi_ j-x)) <= s'*N (xi_ j-x)) ->
  (forall p, 0 < p < r -> exists m : R, 0 < m /\
    \forall j \near \oo, (m%:E <= varifold_weight (V_ j) (K (xi_ j) p))%E) -> False.
Proof.
move=> delt1 delt2 s_range lambda_condition t_range dt M0 L0 d_lim t_lim centres bounded
  fixed_centres fixed_offsets shifts integral mass variation variation_zero tilt_zero tilt_small lower upper
  s'1 a0 r0 xi_lim closest fails masses.
have [pick [F [V [V0 [increasing F_nonempty [is_V integral_0 weak_upper] approach [agrees _ confines]]]]]] :=
  @menne_3_12_normalised_height_limit Q delta1 delta2 s d t lambda M L F_ f_ V_ d_ t_ variation_ tilt_
    delt1 delt2 s_range lambda_condition t_range dt M0 L0 d_lim t_lim centres bounded fixed_centres fixed_offsets
    shifts integral mass variation variation_zero tilt_zero tilt_small lower upper.
have [/andP[lambda0 lambda1] _] := lambda_condition.
have [t0 t1] := andP t_range.
have radius_range : 0 < lambda*t < 1.
  apply/andP; split; first exact: mulr_gt0 lambda0 t0.
  have smaller : lambda*t < t by rewrite -{2}(mul1r t) ltr_pM2r.
  exact: lt_le_trans smaller t1.
have infty := menne_increasing_cvg increasing.
have xi_sub := cvg_comp pick xi_ infty xi_lim.
have t_sub := cvg_comp pick (fun j => (t_ j : R^o)) infty t_lim.
have radius : (fun j => (lambda*t_ (pick j) : R^o)) @ \oo --> (lambda*t : R^o).
  exact: cvgM (cvg_cst (lambda : R^o)) t_sub.
have lower_mass p : 0 < p < r -> exists m : R, 0 < m /\
    \forall j \near \oo, (m%:E <= varifold_weight (V_ (pick j)) (K (xi_ (pick j)) p))%E.
  move=> pr; have [m [m0 bound]] := masses p pr.
  by exists m; split; [exact: m0 | exact: (@menne_increasing_cvg pick increasing _ bound)].
exact (@menne_3_12_no_additional_limit_point R k.+1 l T F (fun j => F_ (pick j)) V V0 (fun j => V_ (pick j))
  s' a (lambda*t) r (fun j => lambda*t_ (pick j)) xi (fun j => xi_ (pick j)) s'1 a0 radius_range r0 F_nonempty
  is_V integral_0.1 (fun j => (integral (pick j)).1) agrees weak_upper xi_sub radius approach
  (fun j => closest (pick j)) (fun j => fails (pick j)) lower_mass confines).
Qed.

End MultilayerNormalisedHeightSequence.
