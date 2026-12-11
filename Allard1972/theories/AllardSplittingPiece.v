(** Allard (1972), proof of 6.1, p. 457: the estimates 6.1(9), (10) and
    (11) for one of the varifolds V_j = V ⌞ {(x, S) : (x, S) ∈ A} with A
    open. For y ∈ Y_j the varifolds V_j and V agree over an open ball
    U(y, ε) with ε > σ; this gives the estimates for 0 < r ≤ σ from 6.1(5)
    and (6), and the equality of densities. For σ < r < η they follow from
    ||V|| B(y, η) ≤ C ||V|| B(y, σ), which holds since y ∉ Y_0, from the
    bound (15) for ||δV_j|| B(y, η), and from 6.1(6) with r = η. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology lra ring.
From Federer Require Import EuclideanInnerProduct InnerMetric MetricClosedBalls
  MetricSubsetBackground EuclideanClosedBallCompact MetricDensities PartialFunctionUP
  MeasureUP MeasureBasic MeasureRestriction TopologicalBorel IsotropyGroupTopology.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalVarifoldRestriction AllardSplittingLocal.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardSplittingPiece.
Variables (R : realType) (n k : nat).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation G := (projection_grassmann R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Local Notation Ball := (@metric_closed_ball R X).
Variable W : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` W)).
Local Notation inc := (set_val : L -> GB).
Local Notation ambient V := (@allard_local_to_ambient R n k W V).
Local Notation weight V := (varifold_weight (ambient V)).
Local Notation variation V := (@allard_local_total_first_variation R n k W V).
Local Notation tilt := (@allard_tilt_integral R n k W).

(** Source for [allard_6_1_piece]: the proof of Allard 6.1(9), (10) and
    (11), p. 457, for one y ∈ Y_j. Supporting result. *)
Theorem allard_6_1_piece (V : set L -> \bar R) (A : set GB) (T : G) (y : X) (c : R)
    (xi Rad eta sigma eps beta C9 C10 : R) :
  open W -> @allard_local_varifold R n k W V -> open A ->
  0 <= xi -> 0 < sigma -> sigma < eps -> sigma <= eta -> eta < Rad -> 0 <= beta ->
  1 <= C10 -> 1 <= C9 -> eta * beta * C10 <= C9 ->
  (forall r, 0 < r -> r < Rad ->
    (Rad%:E * variation V (Ball y r) <= xi%:E * weight V (Ball y r))%E) ->
  (forall r, 0 < r -> r < Rad -> (tilt V T (Ball y r) <= xi%:E * weight V (Ball y r))%E) ->
  (weight V (Ball y eta) <= C10%:E * weight V (Ball y sigma))%E ->
  (variation (measure_restrict V (inc @^-1` A)) (Ball y eta) <=
    (beta * xi)%:E * weight V (Ball y eta))%E ->
  (forall z : L, mdist y (inc z).1 < eps -> A (inc z)) ->
  partial_function_graph (metric_density k (weight V)) y c%:E ->
  let Vj := measure_restrict V (inc @^-1` A) in
  [/\ forall r, 0 < r -> r < eta ->
      (eta%:E * variation Vj (Ball y r) <= (C9 * xi)%:E * weight Vj (Ball y r))%E,
    forall r, 0 < r -> r < eta ->
      (tilt Vj T (Ball y r) <= (C10 * xi)%:E * weight Vj (Ball y r))%E &
    partial_function_graph (metric_density k (weight Vj)) y c%:E].
Proof.
move=> open_W is_V open_A xi0 sigma0 sigma_eps sigma_eta eta_Rad beta0 C10_1 C9_1 C9_bound
  hyp5 hyp6 compare hyp15 over_A density Vj.
have [measure_V radon_V] := is_V.
pose O := [set x : X | mdist y x < eps].
have open_O : open O := metric_open_ball_open y eps.
have O_y : O y by rewrite /O /= mdistxx; exact: lt_trans sigma_eps.
have open_preimage : open (inc @^-1` A).
  exact: (continuousP (inc : L -> GB)).1 (@set_type_val_continuous GB (pi @^-1` W)) A open_A.
have is_Vj : @allard_local_varifold R n k W Vj.
  exact: allard_local_varifold_restrict is_V (open_borel_set open_preimage).
have agree : allard_local_agree_over Vj V O.
  by apply: allard_local_restrict_agree=> z hz; exact: over_A.
have small_ball r : r <= sigma -> Ball y r `<=` O.
  by move=> r_sigma x hx; rewrite /O /=; apply: le_lt_trans hx (le_lt_trans r_sigma sigma_eps).
have weight_eq r : r <= sigma -> weight Vj (Ball y r) = weight V (Ball y r).
  by move=> r_sigma; exact: allard_local_weight_agree agree _ (small_ball r r_sigma).
have variation_eq r : r <= sigma -> variation Vj (Ball y r) = variation V (Ball y r).
  move=> r_sigma.
  exact: allard_local_variation_agree is_Vj is_V open_O agree _ (small_ball r r_sigma).
have tilt_eq r : r <= sigma -> tilt Vj T (Ball y r) = tilt V T (Ball y r).
  move=> r_sigma.
  apply: (@allard_tilt_agree R n k W Vj V O T (Ball y r) is_Vj is_V agree).
  - exact: metric_closed_ball_closed.
  - exact: small_ball.
have measure_variation := @allard_local_total_first_variation_is_measure R n k W Vj is_Vj.
have weight_ge0 (Z : set L -> \bar R) B : is_measure Z -> (0 <= weight Z B)%E.
  by move=> measure_Z; exact: (measure_nonnegative measure_Z).
have measure_Vj : is_measure Vj by have [] := is_Vj.
have Vj_le B : (weight Vj B <= weight V B)%E.
  by apply: (measure_mono measure_V)=> z [].
have weight_mono r s : r <= s -> (weight Vj (Ball y r) <= weight Vj (Ball y s))%E.
  move=> rs; apply: (measure_mono measure_Vj)=> z hz; rewrite /metric_closed_ball /=.
  exact: le_trans hz rs.
have scale_up (C : R) B : 1 <= C -> (xi%:E * weight Vj B <= (C * xi)%:E * weight Vj B)%E.
  move=> C1; apply: lee_wpmul2r; first exact: weight_ge0.
  by rewrite lee_fin ler_peMl.
split.
- move=> r r0 r_eta; have r_Rad := lt_trans r_eta eta_Rad.
  have [r_sigma|sigma_r] := lerP r sigma.
    rewrite (variation_eq r r_sigma); apply: le_trans _ (scale_up C9 (Ball y r) C9_1).
    rewrite (weight_eq r r_sigma); apply: le_trans _ (hyp5 r r0 r_Rad).
    apply: lee_wpmul2r.
      exact: (measure_nonnegative (allard_local_total_first_variation_is_measure is_V)).
    by rewrite lee_fin ltW.
  have var_mono : (variation Vj (Ball y r) <= variation Vj (Ball y eta))%E.
    apply: (measure_mono measure_variation)=> x hx; rewrite /metric_closed_ball /=.
    exact: le_trans hx (ltW r_eta).
  have weight_sigma : (weight V (Ball y sigma) <= weight Vj (Ball y r))%E.
    by rewrite -(weight_eq sigma (lexx _)); exact: weight_mono (ltW sigma_r).
  have eta0 : 0 <= eta := le_trans (ltW sigma0) sigma_eta.
  apply: le_trans (lee_wpmul2l (_ : (0 <= eta%:E)%E) var_mono) _; first by rewrite lee_fin.
  apply: le_trans (lee_wpmul2l (_ : (0 <= eta%:E)%E) hyp15) _; first by rewrite lee_fin.
  have chain : ((beta * xi)%:E * weight V (Ball y eta) <=
      (beta * xi)%:E * (C10%:E * weight Vj (Ball y r)))%E.
    apply: lee_wpmul2l; first by rewrite lee_fin mulr_ge0.
    apply: le_trans compare _; apply: lee_wpmul2l; first by rewrite lee_fin; lra.
    exact: weight_sigma.
  apply: le_trans (lee_wpmul2l (_ : (0 <= eta%:E)%E) chain) _; first by rewrite lee_fin.
  rewrite !muleA -!EFinM; apply: lee_wpmul2r; first exact: weight_ge0.
  rewrite lee_fin; apply: le_trans (ler_wpM2r xi0 C9_bound).
  by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
- move=> r r0 r_eta; have r_Rad := lt_trans r_eta eta_Rad.
  have [r_sigma|sigma_r] := lerP r sigma.
    rewrite (tilt_eq r r_sigma); apply: le_trans _ (scale_up C10 (Ball y r) C10_1).
    by rewrite (weight_eq r r_sigma); exact: hyp6.
  have eta0 : 0 < eta := lt_le_trans sigma0 sigma_eta.
  apply: le_trans (allard_tilt_restrict_le T is_V open_A _) _.
    by move=> x hx; rewrite /metric_closed_ball /=; exact: le_trans hx (ltW r_eta).
  apply: le_trans (hyp6 eta eta0 eta_Rad) _.
  rewrite [(C10 * xi)%R]mulrC EFinM -muleA; apply: lee_wpmul2l; first by rewrite lee_fin.
  apply: le_trans compare _; apply: lee_wpmul2l; first by rewrite lee_fin; lra.
  by rewrite -(weight_eq sigma (lexx _)); exact: weight_mono (ltW sigma_r).
- by apply/(allard_local_density_agree open_O O_y agree).
Qed.

End AllardSplittingPiece.
