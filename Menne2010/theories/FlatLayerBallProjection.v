(** Menne (2010), proof of 3.1, p. 379.
    The projection of the support in the open ball is relatively
    closed and discrete in the fixed normal coordinates. The
    density value is constant along each fibre in the ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric Hom
  EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanDistributionMeasureContext EuclideanClosedBallCompact
  HausdorffMeasure RadonSupport RadonMeasureUP EuclideanLebesgueDimensions
  MetricClosedBalls MetricDensities PartialFunctionUP MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureSupportUP MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardRectifiableSeries AllardRectifiableStructure AllardIntegralDensity.
From Menne2010 Require Import FlatLayerStationaryBoxes FlatLayerBallSaturation FlatLayerTransverseProjection
  FlatLayerRectangleDensity TransverseAtomicSupport FlatLayerSliceMass FlatLayerWholeSliceMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerBallProjection.
Variables (R : realType) (k l : nat).
Local Notation E n := (R_n R n).
Local Notation P n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (P (k+l))).
Local Notation Y0 := (inner_metric_space (P k)).
Local Notation Y := (inner_metric_space (P l)).
Local Notation F n := (real_norm_metric_space (inner_norm_real_norm (P n))).
Local Notation PX := (@euclidean_first_block_map R k l).
Local Notation QX := (@euclidean_last_block_map R k l).
Local Notation join := (@euclidean_block_join R k l).
Local Notation GB := (grassmann_bundle R (k+l) k).
Variables (V : set GB -> \bar R) (T : projection_grassmann R (k+l) k).
Local Notation mu := (varifold_weight V).
Local Notation S := (measure_support mu).
Local Notation proj := (set_val T : Hom (E (k+l)) (E (k+l))).
Local Notation atoms nu := [set y : F l | exists i : nat, (0 < i)%N /\ nu [set y] = (i%:R)%:E].
Variables (a : X) (r : R).
Local Notation U := [set x : X | mdist a x < r].
Local Notation L := (@euclidean_lebesgue_measure R k).

Theorem menne_flat_layer_ball_projection :
  is_integral_varifold V -> 0 < r -> is_stationary_in V U ->
  measure_almost_everywhere_on V ((@grassmann_bundle_point R (k+l) k) @^-1` U)
    [set z | z.2 = T] ->
  exists F0 J0 : Hom (E (k+l)) (E (k+l)),
    let q := hom_comp QX F0 in
    let B := [set y : F l | mdist (q a : F l) y < r] in
    let projected := (q : X -> F l) @` (U `&` S) in
    [ /\ (cancel F0 J0 /\ cancel J0 F0),
      (forall x : X, q x = 0 <-> proj x = x),
      (continuous (q : X -> F l) /\ (q : X -> F l) @` U = B) &
      (forall x z, U x -> U z -> q x = q z ->
        (forall c, partial_function_graph (metric_density k mu) x c <->
          partial_function_graph (metric_density k mu) z c) /\ (S x <-> S z)) /\
      (forall x, U x -> exists m : nat,
        [ /\ (S x <-> (0 < m)%N),
          (forall z, U z -> q z = q x ->
            partial_function_graph (metric_density k mu) z (m%:R)%:E) &
          forall A : set X, A `<=` U `&` [set z | q z = q x] ->
            mu A = ((m%:R)%:E * @hausdorff_measure R X k A)%E ]) /\
      (exists H : set (F l), closed H /\ projected = B `&` H) /\
      (forall y, projected y ->
        exists W : set (F l), [ /\ open W, W y & W `&` projected = [set y] ]) ].
Proof.
move=> integral_V r0 stationary fixed_T.
have open_U := @metric_open_ball_open R X a r.
have [F0 [J0 [[FJ JF] kernel [cp cq] squares boxes]]] :=
  @menne_flat_layer_stationary_boxes R k l V T U integral_V open_U stationary fixed_T.
pose p := hom_comp PX F0.
pose q := hom_comp QX F0.
pose j u v := J0 (join (u,v)).
have j_p u v : p (j u v) = u.
  rewrite /p /j hom_compE JF.
  change ((euclidean_block_split (join (u,v))).1 = u).
  by rewrite euclidean_block_joinK.
have j_q u v : q (j u v) = v.
  rewrite /q /j hom_compE JF.
  change ((euclidean_block_split (join (u,v))).2 = v).
  by rewrite euclidean_block_joinK.
have j_cancel x : j (p x) (q x) = x.
  rewrite /j /p /q !hom_compE.
  change (J0 (join (euclidean_block_split (F0 x))) = x).
  by rewrite euclidean_block_splitK FJ.
have positive_atom (nu : set (F l) -> \bar R) (y : F l) :
    atoms nu y -> (0 < nu [set y])%E.
  by move=> [i [i0 equal]]; rewrite equal lte_fin ltr0n.
have atom_support (nu : set (F l) -> \bar R) (y : F l) :
    is_measure nu -> atoms nu y -> @measure_support R Y nu y.
  move=> measure_nu atom_y.
  apply: (measure_support_neighborhood_law (@measure_support_specification R Y nu) y).2.
  move=> W _ Wy zero.
  have singleton_W : [set y] `<=` W by move=> z ->.
  have h := @measure_mono R Y nu measure_nu [set y] W singleton_W.
  by have h' := lt_le_trans (positive_atom nu y atom_y) h; move: h'; rewrite zero ltxx.
have exists_density z : U z -> exists c : \bar R,
    partial_function_graph (metric_density k mu) z c /\ (S z <-> (0 < c)%E).
  move=> hz.
  have [d [K [nu [d0 [measure_nu _] _ [_ concentrated] [density _]]]]] := boxes z hz.
  have pz : mdist (p z : F k) (p z : F k) < d by rewrite mdistxx.
  have qz : mdist (q z : F l) (q z : F l) < d by rewrite mdistxx.
  have [value support] := density z pz qz.
  exists (nu [set q z]); split; first exact value.
  rewrite support; split; first exact: positive_atom.
  move=> positive; case: (pselect (atoms nu (q z)))=> // outside.
  have subset : [set q z] `<=` [set y : F l | mdist (q z : F l) y < d] `\` atoms nu.
    by move=> y ->; split.
  have zero := @measure_null_subset R (F l) nu measure_nu _ _ subset concentrated.
  by move: positive; rewrite zero ltxx.
have locally_constant z : U z -> exists W : set X, exists c : \bar R,
    [ /\ open W, W z &
      forall x, U x -> W x -> q x = q z -> partial_function_graph (metric_density k mu) x c ].
  move=> hz.
  have [d [K [nu [d0 _ _ _ [density _]]]]] := boxes z hz.
  pose A := [set x : F k | mdist (p z : F k) x < d].
  pose B := [set y : F l | mdist (q z : F l) y < d].
  have open_A := @metric_open_ball_open R (F k) (p z) d.
  have open_B := @metric_open_ball_open R (F l) (q z) d.
  exists ((p @^-1` A) `&` (q @^-1` B)), (nu [set q z]); split.
  - exact: openI ((continuousP (p : X -> F k)).1 cp A open_A)
      ((continuousP (q : X -> F l)).1 cq B open_B).
  - split.
    + by change (mdist (p z : F k) (p z) < d); rewrite mdistxx.
    + by change (mdist (q z : F l) (q z) < d); rewrite mdistxx.
  - by move=> x _ [px qx] equal; rewrite -equal; exact: (density x px qx).1.
have saturated := @menne_flat_layer_ball_saturation R k (k+l) l q a r mu exists_density locally_constant.
have closed_support := @measure_support_closed R X mu.
have [projection_ball [projection_eq projection_closed]] := @menne_flat_layer_transverse_projection R k l
  (p : X -> F k) (q : X -> F l) j j_p j_q squares a r S r0 closed_support
  (fun x z hx hz same hS => ((saturated x z hx hz same).2).1 hS).
have [measure_mu radon_mu] := allard_3_1 (integral_varifold_rectifiable integral_V).1.
have slices x : U x -> exists m : nat, [ /\ (S x <-> (0 < m)%N),
    (forall z, U z -> q z = q x ->
      partial_function_graph (metric_density k mu) z (m%:R)%:E) &
    forall A : set X, A `<=` U `&` [set z | q z = q x] ->
      mu A = ((m%:R)%:E * @hausdorff_measure R X k A)%E ].
  move=> hx.
  have [d [K [nu [d0 [measure_nu _] _ [_ concentrated] [density _]]]]] := boxes x hx.
  have px : mdist (p x : F k) (p x) < d by rewrite mdistxx.
  have qx : mdist (q x : F l) (q x) < d by rewrite mdistxx.
  have [density_x atom_x] := density x px qx.
  case: (pselect (S x))=> supported.
  - have [m [m0 mass_x]] := atom_x.1 supported.
    have same_density z : U z -> q z = q x ->
        partial_function_graph (metric_density k mu) z (m%:R)%:E.
      move=> hz equal; apply: ((saturated x z hx hz (esym equal)).1 _).1.
      by rewrite -mass_x.
    exists m; split; first by split.
    + exact: same_density.
    + apply: (@menne_flat_layer_whole_slice_mass R k l mu p q j j_p j_q j_cancel squares a r (q x) m
        measure_mu radon_mu cp cq r0 m0).
      move=> u hu.
      pose z := j u (q x).
      have hz : U z := hu.
      have q_same : q z = q x := j_q u (q x).
      have pu : p z = u := j_p u (q x).
      have [e [J [tau [e0 _ [compact_J [J_U box_J]] _ [density_z rectangles_z]]]]] := boxes z hz.
      pose W := [set v : F k | mdist (p z : F k) v < e].
      pose D := [set v : F l | mdist (q z : F l) v < e].
      pose CW := @metric_closed_ball R Y0 (p z) e.
      have open_WF := @metric_open_ball_open R (F k) (p z) e.
      have open_W := (continuousP (fun v : Y0 => (v : F k))).1
        (@euclidean_distribution_inner_to_norm R k) W open_WF.
      have W_u : W u.
        by change (mdist (p z : F k) u < e); rewrite pu mdistxx.
      have D_y : D (q x).
        by change (mdist (q z : F l) (q x) < e); rewrite q_same mdistxx.
      have pz : W (p z).
        by change (mdist (p z : F k) (p z) < e); rewrite mdistxx.
      have qz : D (q z).
        by change (mdist (q z : F l) (q z) < e); rewrite mdistxx.
      have singleton := (density_z z pz qz).1.
      have mass_z := partial_function_single_valued (same_density z hz q_same) singleton.
      have mass_y : tau [set q x] = (m%:R)%:E by rewrite -[q x]q_same -mass_z.
      exists W; split; [exact open_W | exact W_u | |].
      * move=> v Wv; apply: J_U; apply: box_J; split.
        -- by change (W (p (j v (q x)))); rewrite j_p.
        -- by change (D (q (j v (q x)))); rewrite j_q.
      * exact: (@menne_flat_layer_slice_mass R k l mu tau p q W D J CW measure_mu radon_mu
          rectangles_z (q x) m open_WF D_y m0 mass_y cp cq compact_J
          (@euclidean_closed_metric_ball_compact R k (p z) e) (fun v hv => ltW hv) box_J).
  - have zero_atom : nu [set q x] = 0%E.
      apply: (@measure_null_subset R (F l) nu measure_nu _ _ _ concentrated)=> y ->.
      by split=> // positive; apply: supported; exact: atom_x.2 positive.
    have density0 : partial_function_graph (metric_density k mu) x 0%E by rewrite -zero_atom.
    exists 0%N; split.
    + by split; [move=> hx'; contradiction | rewrite ltnn].
    + move=> z hz equal; apply: ((saturated x z hx hz (esym equal)).1 _).1.
      exact density0.
    + move=> A A_slice.
      change (mu A = (0 * @hausdorff_measure R X k A)%E).
      rewrite mul0e.
      apply: (@measure_null_subset R X mu measure_mu _ _ _ (radon_support_complement_null measure_mu radon_mu)).
      move=> z Az; have [hz equal] := A_slice z Az.
      exact: (fun supp_z => supported ((saturated x z hx hz (esym equal)).2.2 supp_z)).
exists F0, J0; split; [by split | exact kernel | by split |].
split; first exact saturated.
split; first exact slices.
split.
- exists ((j (p a)) @^-1` S); split; [exact: projection_closed | exact: projection_eq].
- move=> y in_projection.
  rewrite projection_eq in in_projection.
  have [in_B center_support] := in_projection.
  pose x0 := j (p a) y.
  have x0_U : U x0.
    have h := squares a x0.
    rewrite /x0 j_p j_q mdistxx expr0n // add0r in h.
    change (mdist a x0 < r).
    by rewrite -(ltr_sqr (mdist_ge0 a x0) (ltW r0)) h
      (ltr_sqr (mdist_ge0 (q a : F l) y) (ltW r0)).
  have [d [K [nu [d0 [measure_nu radon_nu] _ [_ concentrated] [density _]]]]] := boxes x0 x0_U.
  pose B0 := [set z : F l | mdist (q x0 : F l) z < d].
  pose big_atoms := [set z : F l | (1 <= nu [set z])%E].
  have small_big : atoms nu `<=` big_atoms.
    move=> z [i [i0 equal]].
    change ((1%N%:R)%:E <= nu [set z])%E.
    by rewrite equal lee_fin ler_nat.
  have nu_null : nu (B0 `\` big_atoms) = 0%E.
    apply: (@measure_null_subset R (F l) nu measure_nu _ _ _ concentrated)=> z [hz outside].
    by split=> // hz_atom; apply: outside; exact: small_big.
  have open_B0F := @metric_open_ball_open R (F l) (q x0) d.
  have open_B0Y : @open Y B0 := (continuousP (fun z : Y => (z : F l))).1
    (@euclidean_distribution_inner_to_norm R l) B0 open_B0F.
  have radon_Y := (menne_flat_layer_radon_coordinates measure_nu).2 radon_nu.
  have [_ isolate] := @menne_transverse_atomic_support R l nu measure_nu radon_Y B0 open_B0Y nu_null.
  have x0_q : q x0 = y := j_q (p a) y.
  have y_B0 : B0 y.
    by change (mdist (q x0 : F l) y < d); rewrite x0_q mdistxx.
  have px0 : mdist (p x0 : F k) (p x0 : F k) < d by rewrite mdistxx.
  have qx0 : B0 (q x0) by change (mdist (q x0 : F l) (q x0) < d); rewrite mdistxx.
  have atom_y : atoms nu y.
    by rewrite -[y]x0_q; exact: ((density x0 px0 qx0).2).1 center_support.
  have y_support := atom_support nu y measure_nu atom_y.
  have [W [open_W Wy W_B0 W_only]] := isolate y y_B0 y_support.
  have open_WF : @open (F l) W := (continuousP (fun z : F l => (z : Y))).1
    (@euclidean_distribution_norm_to_inner R l) W open_W.
  exists W; split; [exact open_WF | exact Wy |].
  apply/seteqP; split=> z.
  + move=> [Wz z_projection].
    have [_ z_support] : [set z : F l | mdist (q a : F l) z < r] z /\ S (j (p a) z).
      by move: z_projection; rewrite projection_eq.
    have pz : mdist (p x0 : F k) (p (j (p a) z) : F k) < d.
      by rewrite /x0 !j_p mdistxx.
    have qz : B0 (q (j (p a) z)) by rewrite j_q; exact: W_B0 z Wz.
    have z_atom : atoms nu z by rewrite -[z](@j_q (p a) z); exact: ((density _ pz qz).2).1 z_support.
    have sup_z := atom_support nu z measure_nu z_atom.
    by rewrite -W_only; split.
  + by move=> ->; split; [exact Wy | rewrite projection_eq; split].
Qed.

End FlatLayerBallProjection.
