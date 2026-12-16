(** Menne (2010), proof of Lemma 3.12(1)–(2), pp. 387–389.
    Combine the dilation, component translations and orthogonal
    alignment. The result retains the closed-ball excess or the
    additional point that would contradict the stationary limit. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom
  MetricClosedBalls CoveringFamilyUP CompactSupportFunctionUP EuclideanBallVolume RealPower HomeomorphismUP
  EuclideanRectangularAdjoint OrthogonalMaps MeasureBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardLocalVarifoldSimilarity AllardVarifoldBlowup AllardFirstVariationFunctional
  AllardImageVarifoldUP AllardImageVarifold.
From Menne2010 Require Import MultilayerStatements MultilayerHomothety MultilayerHeightSimilarity
  MultilayerHeightRelocation MultilayerHeightOrthogonalMass MultilayerHeightPointTransport MultilayerTiltMeasure
  MultilayerUniformOffsetSmallness MultilayerPlaneAlignment MultilayerAlignOffsetCounterexample MultilayerOrthogonalVarifold.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerHeightNormalisation.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation B y p := (@metric_open_ball R X y p).
Local Notation K y p := (@metric_closed_ball R X y p).
Local Notation U F p := (\bigcup_(x in [set` F]) B x p).
Local Notation W F p := (\bigcup_(x in [set` F]) K x p).
Local Notation P T := (set_val T : Hom E E).
Local Notation C F z T s t := (\bigcup_(x in [set` F]) @menne_cone_part R k.+1 l T s x (x+z) t).
Variables (F : {fset X}) (T T0 : projection_grassmann R n k.+1) (V : set GB -> \bar R) (zeta : E).
Variables (Q : nat) (M delta1 delta2 s epsilon d t : R).
Local Notation power := (1-k.+1%:R^-1).
Local Notation variation := (total_first_variation V).
Local Notation tilt := (menne_tilt_measure T V).
Local Notation mu := (varifold_weight V).

Theorem menne_3_12_normalise_parallel_height :
  (0 < l)%N -> F != fset0 -> (#|`F| <= Q)%N -> 0 <= M -> 0 <= epsilon -> 0 <= d -> 0 < t -> d <= M*t ->
  is_integral_varifold V -> (V setT <= (M*omega*(d+t)^+k.+1)%:E)%E ->
  (forall x y, x \in F -> y \in F -> P T (y-x) = 0) -> N zeta <= d -> P T zeta = zeta ->
  (forall q, 0 < q <= d+t -> (((Q%:R-delta1)*omega*q^+k.+1)%:E <= mu (U F q))%E) ->
  (forall x q, x \in F -> 0 < q < d+t -> menne_good_ball mu variation tilt epsilon x q) ->
  (mu (C F zeta T s t) <= ((Q%:R+1-delta2)*omega*t^+k.+1)%:E)%E ->
  let c := (d+t)^-1 in
  let D := 2*Q%:R in let L := D+(2+2*D)*Q%:R+1 in
  let e := epsilon*(1+Q%:R*real_power (M*omega) power+Q%:R*Q%:R*(M*omega)) in
  exists (G : {fset X}) (V' : set GB -> \bar R) (zeta' : E),
    [ /\ @menne_3_11_normalised_data R k l T0 Q delta1 0 (1+M)^-1 (M*omega) L e G (fun x => x+zeta') V' (c*d) (c*t),
      (varifold_weight V' (C G zeta' T0 s (c*t)) <= ((Q%:R+1-delta2)*omega*(c*t)^+k.+1)%:E)%E,
      (forall p, 0 <= c * p < 1 -> varifold_weight V' (W G (c * p)) = ((c^+k.+1)%:E * mu (W F p))%E) &
      forall (y : X) (x : F) (h slope : R), 0 <= slope -> mdist (val x) y <= t/2 ->
        (forall z, z \in F -> h <= mdist z y /\ N (P T (y-z)) < slope*N (y-z)) ->
        exists (y' : X) (x' : X),
          [ /\ x' \in G, mdist x' y' = c*mdist (val x) y,
            (forall z, z \in G -> c*h <= mdist z y' /\ N (P T0 (y'-z)) < slope*N (y'-z)) &
            forall p, c * p < 1/2 -> varifold_weight V' (K y' (c * p)) = ((c^+k.+1)%:E * mu (K y p))%E ] ].
Proof.
move=> l0 nonempty card_F M0 epsilon0 d0 t0 dt_M integral_V mass flat shift_norm shift_plane lower small upper c D L e.
have c0 : 0 < c by rewrite /c invr_gt0; exact: ltr_wpDl d0 t0.
have ct0 := mulr_gt0 c0 t0.
pose h := @allard_similarity R n c 0.
pose F1 := @menne_rescale_centres R n (d+t) F.
pose V1 := @varifold_blowup R n k.+1 V 0 c.
pose zeta1 := c*:zeta.
have [ [card_F1 [integral_1 mass_1]] [cd0 [ct_lower radii]] [flat_1 [length_1 tangent_1]]
  lower_1 [small_1 [cone_1 closed_1]] ] :=
  @menne_3_12_rescale_height_data R k l F T V zeta M (Q%:R-delta1) (Q%:R+1-delta2) s epsilon (d+t) d t
    M0 epsilon0 d0 t0 dt_M erefl integral_V mass flat shift_norm shift_plane lower small upper.
have F1_nonempty : F1 != fset0 by rewrite -cardfs_eq0 card_F1 cardfs_eq0.
have F1_card : (#|`F1| <= Q)%N by rewrite card_F1.
have codimension : (k.+1 < n)%N by rewrite -{1}(addn0 k.+1) ltn_add2l.
have ct1 : c*t <= 1 by rewrite -radii lerDr.
pose bvar := epsilon*real_power (M*omega) power.
pose btilt := epsilon*(M*omega).
have bvar0 : 0 <= bvar by rewrite /bvar mulr_ge0 ?real_power_nonnegative.
have volume0 := mulr_ge0 M0 (ltW (@euclidean_unit_ball_volumeE R k.+1).2).
have btilt0 : 0 <= btilt := mulr_ge0 epsilon0 volume0.
have [F2 [V2 [[F2_nonempty F2_card F2_flat bounded_2] [integral_2 total_2]
    [open_2 closed_2 cone_2] [variation_2 tilt_2] point_2]]] :=
  @menne_3_12_relocate_parallel_height_data R k.+1 l F1 T V1 zeta1 Q s (c*d) (c*t) bvar btilt
    codimension ct0 (ltac:(by rewrite radii)) F1_nonempty F1_card integral_1 (le_lt_trans mass_1 (ltry _)) bvar0 btilt0
    flat_1 length_1 (fun x Fx => (small_1 x Fx).1) (fun x Fx => (small_1 x Fx).2).
pose f2 (x : X) := (x+zeta1 : X).
have add_difference (x y : X) : (f2 y-f2 x : E) = y-x by rewrite /f2 opprD addrACA addrN addr0.
have projection_2 x y : x \in F2 -> y \in F2 -> P T (y-x) = 0.
  by move=> Fx Fy; rewrite -(hom_as_linearE (P T)) linearB !hom_as_linearE (F2_flat x Fx) (F2_flat y Fy) subrr.
have e_var : Q%:R*bvar <= e.
  have remaining : 0 <= Q%:R*Q%:R*(M*omega) by apply: mulr_ge0 volume0; apply: mulr_ge0; exact: ler0n.
  rewrite /bvar mulrCA /e; apply: (@ler_wpM2l R epsilon epsilon0).
  by rewrite addrAC lerDr addr_ge0 ?ler01.
have e_tilt : Q%:R*(Q%:R*btilt) <= e.
  have remaining : 0 <= Q%:R*real_power (M*omega) power by rewrite mulr_ge0 ?ler0n ?real_power_nonnegative.
  have regroup : Q%:R*(Q%:R*btilt) = epsilon*(Q%:R*Q%:R*(M*omega)) by rewrite /btilt; ring.
  rewrite regroup /e; apply: (@ler_wpM2l R epsilon epsilon0).
  by rewrite lerDr addr_ge0 ?ler01.
have data : @menne_3_11_normalised_data R k l T Q delta1 0 (1+M)^-1 (M*omega) L e F2 f2 V2 (c*d) (c*t).
  constructor.
  - by apply/andP; split.
  - exact: radii.
  - exact: F2_nonempty.
  - by rewrite F2_card.
  - exact: bounded_2.
  - by move=> x y Fx Fy; rewrite (projection_2 x y Fx Fy) inner_norm0 mul0r.
  - by move=> x y Fx Fy; rewrite add_difference (projection_2 x y Fx Fy) inner_norm0 mul0r.
  - by move=> x Fx; rewrite /f2 addrAC subrr add0r; split.
  - exact: integral_2.
  - rewrite total_2 varifold_weightE; apply: le_trans _ mass_1.
    exact: (measure_mono (varifold_measure integral_1.1) (subsetT _)).
  - move=> p pr.
    have equality : varifold_weight V2 (U F2 p) = varifold_weight V1 (U F1 p) := open_2 p (andP pr).2.
    have bound := lower_1 p pr.
    by rewrite equality; exact: bound.
  - by apply: le_trans variation_2 _; rewrite lee_fin.
  - by move=> g compact_g unit_g; exact: le_trans (tilt_2 g compact_g unit_g) e_tilt.
have [u [orthogonal_u aligns]] := @menne_3_11_orthogonal_plane_alignment R n k.+1 T T0.
pose l_u := hom_of_linear u.
pose DF := (fun _ : E => l_u).
pose G : {fset X} := [fset (u x : X) | x in F2]%fset.
pose V' := @image_varifold R n k.+1 u DF V2.
pose zeta' := u zeta1.
have align := fun x => esym (aligns x).
have [rotated _] := @menne_3_11_align_offset_counterexample R k l T T0 u orthogonal_u align
  Q delta1 0 (1+M)^-1 (M*omega) L e F2 f2 V2 (c*d) (c*t) data.
have inverse_r := homeomorphism_right_inverse (@menne_3_11_orthogonal_homeomorphism R n u orthogonal_u).
have offset_equal : (fun x : X => (u (f2 (hom_as_linear (euclidean_rectangular_adjoint l_u) x)) : X)) =
    (fun x : X => (x+zeta' : X)).
  by apply: funext=> x; rewrite /f2 linearD inverse_r.
rewrite offset_equal in rotated.
exists G, V', zeta'; split; first exact: rotated.
- rewrite (@menne_3_12_orthogonal_cone_union_mass R k.+1 l T T0 u orthogonal_u align V2 F2 zeta1 s (c*t) integral_2.1).
  by rewrite cone_2; exact: cone_1.
- move=> p pr.
  by rewrite (@menne_3_12_orthogonal_closed_union_mass R k.+1 l u orthogonal_u V2 F2 (c * p) integral_2.1)
    closed_2 // closed_1.
- move=> y x hsep slope slope0 close failed.
  have Fx : (val x : X) \in F := valP x.
  have hx : h (val x) \in F1.
    rewrite /F1 /menne_rescale_centres /h /c.
    by apply/imfsetP; exists (val x).
  pose x1 : F1 := Sub (h (val x)) hx.
  have y_close : mdist (val x1) (h y) <= 1/2.
    rewrite /x1 /= (@allard_similarity_distance R n c 0 c0).
    have scaled := @ler_wpM2l R c (ltW c0) _ _ close.
    rewrite mulrA in scaled.
    have half0 : 0 <= (2:R)^-1 by rewrite invr_ge0 ler0n.
    exact: le_trans scaled (@ler_wpM2r R _ half0 _ _ ct1).
  have fails_1 z : z \in F1 -> c*hsep <= mdist z (h y) /\ N (P T (h y-z)) < slope*N (h y-z).
    move=> /imfsetP[w Fw equal]; subst z.
    have [lower_distance fail_slope] := failed w Fw; split.
    + rewrite (@allard_similarity_distance R n c 0 c0).
      exact: (@ler_wpM2l R c (ltW c0) _ _ lower_distance).
    + rewrite (@allard_similarityB R n c 0 y w) -(hom_as_linearE (P T)) linearZ hom_as_linearE
        !inner_normZ gtr0_norm // mulrCA.
      by rewrite ltr_pM2l.
  have [y2 [x2 [F2x2 distance failure point_mass]]] := point_2 (h y) x1 (c*hsep) slope slope0 y_close fails_1.
  exists (u y2), (u x2); split.
  + by apply/imfsetP; exists x2.
  + rewrite (@menne_3_12_orthogonal_distance R k.+1 l u orthogonal_u) distance /x1 /=.
    exact: (@allard_similarity_distance R n c 0 c0 (val x) y).
  + move=> z /imfsetP[w Fw equal]; subst z.
    rewrite (@menne_3_12_orthogonal_distance R k.+1 l u orthogonal_u)
      (@menne_3_12_orthogonal_projected_distance R k.+1 l T T0 u orthogonal_u align)
      -linearB (orthogonal_map_norm IP IP orthogonal_u).
    exact: failure w Fw.
  + move=> p p_bound.
    by rewrite (@menne_3_12_orthogonal_closed_ball_mass R k.+1 l u orthogonal_u V2 y2 (c * p) integral_2.1)
      point_mass // (@menne_3_12_scaled_point_ball_mass R n k.+1 c V y p c0 integral_V.1).
Qed.

End MultilayerHeightNormalisation.
