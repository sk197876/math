(** Menne (2010), proof of Lemma 3.11, p. 384. Rotate the
    normalised counterexample to the fixed comparison plane.
    The centre and its offset are rotated together. The weight,
    variation, tilt and both transverse inequalities retain
    their comparison bounds. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  Hom OrthogonalMaps EuclideanRectangularAdjoint HomeomorphismUP EuclideanLinearMaps EquivariantPushforward
  MetricClosedBalls CoveringFamilyUP CompactSupportFunctionUP DaniellSpacePushforward MeasurePushforward
  PushforwardIntegral MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP PartialFunctionUP
  PartialFunctionPrecomposition.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries AllardImageVarifoldUP
  AllardImageVarifoldMaps AllardImageVarifold AllardFirstVariationFunctional AllardWeakTopology.
From Menne2010 Require Import MultilayerStatements WeakLimitFlatPlanes MultilayerUniformOffsetSmallness
  MultilayerOrthogonalPlanes MultilayerOrthogonalVarifold MultilayerOrthogonalIntegral MultilayerOrthogonalVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerAlignOffsetCounterexample.
Variables (R : realType) (k l : nat).
Local Notation n := (k.+1+l)%N.
Local Notation E := (R_n R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k.+1).
Local Notation P S := (set_val S : Hom E E).
Local Notation B x t := (@metric_open_ball R X x t).
Local Notation U S t := (\bigcup_(x in [set` S]) B x t).
Local Notation cone T s x z t := (@menne_cone_part R k.+1 l T s x z t).
Local Notation W F f T s t := (\bigcup_(x in [set` F]) cone T s x (f x) t).
Variables (S T : projection_grassmann R n k.+1) (u : {linear E -> E}).
Local Notation L := (hom_of_linear u).
Local Notation v := (hom_as_linear (euclidean_rectangular_adjoint L)).
Local Notation Fwd := (fun x : X => (u x : X)).
Local Notation DF := (fun _ : E => L).
Local Notation FG := (@image_bundle_map R n k.+1 u DF).
Local Notation image V := (@image_varifold R n k.+1 u DF V).
Hypothesis orthogonal_u : is_orthogonal_map dot dot u.
Hypothesis aligns : forall x, P T (u x) = u (P S x).

Lemma menne_3_11_aligned_plane : @projection_grassmann_image R n k.+1 L S = T.
Proof.
have inverse_r := homeomorphism_right_inverse (@menne_3_11_orthogonal_homeomorphism R n u orthogonal_u).
apply: projection_grassmann_ext; apply: hom_ext=> x.
by rewrite -{1 2}(inverse_r x) (@menne_3_11_orthogonal_image_plane R n k.+1 u orthogonal_u S) aligns.
Qed.

Lemma menne_3_11_aligned_tilt (V : set GB -> \bar R) (g : GB -> R) :
  is_varifold V -> compactly_supported_continuous_functions g ->
  radon_value (image V) (fun z => g z * mdist T z.2) =
    radon_value V (fun z => g (FG z) * mdist S z.2).
Proof.
move=> is_V compact_g.
have immersion := @menne_3_11_orthogonal_immersion R n u orthogonal_u.
have continuous_FG := @image_bundle_map_continuous R n k.+1 u DF
  (immersion_class_one immersion) (immersion_injective immersion).
have proper_FG := @image_bundle_map_proper R n k.+1 u DF
  (immersion_class_one immersion) (immersion_injective immersion) (immersion_proper immersion).
have compact_comp := @compactly_supported_compose R GB GB FG continuous_FG proper_FG g compact_g.
have compact_tilt := @menne_ambient_tilt_product_compact R k.+1 n S (g \o FG) compact_comp.
have tilt_invariant z : mdist T (FG z).2 = mdist S z.2.
  change (mdist T (@projection_grassmann_image R n k.+1 L z.2) = mdist S z.2).
  by rewrite -menne_3_11_aligned_plane (@menne_3_11_orthogonal_grassmann_distance R n k.+1 u orthogonal_u).
pose phi (z : GB) := g z * mdist T z.2.
have graph z value : partial_function_graph (real_total_integrand (fun w => g (FG w) * mdist S w.2)) z value <->
    partial_function_graph (partial_function_precompose FG (real_total_integrand phi)) z value.
  change (partial_function_graph (real_total_integrand (fun w => g (FG w) * mdist S w.2)) z value <->
    partial_function_graph (real_total_integrand (fun w => phi (FG w))) z value).
  by rewrite !real_total_integrand_graph /phi tilt_invariant.
have original := radon_value_integral (varifold_measure is_V) (varifold_radon is_V) compact_tilt.
have pulled := measure_integral_graph_equivalent graph original.
have pushed := (measure_pushforward_integral_iff (varifold_measure is_V) pulled.1 _).1 pulled.
rewrite (@menne_3_11_orthogonal_pushforward R n k.+1 u orthogonal_u V is_V).
exact: (radon_valueP pushed).
Qed.

Theorem menne_3_11_align_offset_counterexample (Q : nat) (delta s a M radius epsilon : R)
    (F : {fset X}) (f : X -> X) (V : set GB -> \bar R) (d t : R) :
  @menne_3_11_normalised_data R k l S Q delta s a M radius epsilon F f V d t ->
  let F' : {fset X} := [fset Fwd x | x in F]%fset in
  let f' (x : X) := u (f (v x)) in
  @menne_3_11_normalised_data R k l T Q delta s a M radius epsilon F' f' (image V) d t /\
  varifold_weight (image V) (W F' f' T s t) = varifold_weight V (W F f S s t).
Proof.
move=> valid F' f'.
have bounded := @offset_centres_bounded R k l S Q delta s a M radius epsilon F f V d t valid.
have centre_slope := @offset_centre_slope R k l S Q delta s a M radius epsilon F f V d t valid.
have image_slope := @offset_image_slope R k l S Q delta s a M radius epsilon F f V d t valid.
have displacement := @offset_displacements R k l S Q delta s a M radius epsilon F f V d t valid.
have lower := @offset_ball_lower R k l S Q delta s a M radius epsilon F f V d t valid.
have tilt := @offset_tilt_bound R k l S Q delta s a M radius epsilon F f V d t valid.
have homeomorphism := @menne_3_11_orthogonal_homeomorphism R n u orthogonal_u.
have inverse_l : cancel u v := homeomorphism_left_inverse homeomorphism.
have injective_u := can_inj inverse_l.
have image_f x : f' (u x) = u (f x) by rewrite /f' inverse_l.
have distance x y : mdist (Fwd x) (Fwd y) = mdist x y.
  by rewrite !inner_metric_distanceE -linearB (orthogonal_map_norm IP IP orthogonal_u).
have distance_zero x : mdist (0:X) (u x : X) = mdist (0:X) x.
  by rewrite -[0 in LHS](linear0 u) distance.
have slope_at x y : N (P T (u y-u x)) = N (P S (y-x)).
  by rewrite -linearB aligns (orthogonal_map_norm IP IP orthogonal_u).
have weight A := @menne_3_11_orthogonal_weight R n k.+1 u orthogonal_u V A (offset_integral_varifold valid).1.
have balls p : Fwd @^-1` U F' p = U F p.
  apply/seteqP; split=> z.
  - move=> [y /imfsetP[x Fx equal] close]; subst y; exists x=> //.
    by move: close; rewrite /metric_open_ball /mkset distance.
  - move=> [x Fx close]; exists (u x); first by apply/imfsetP; exists x.
    by rewrite /metric_open_ball /mkset distance.
have cones : Fwd @^-1` W F' f' T s t = W F f S s t.
  have local x z : (Fwd @^-1` cone T s (u x) (u (f x)) t) z <-> cone S s x (f x) t z.
    rewrite /preimage /menne_cone_part /metric_open_ball /mkset /= distance slope_at.
    by rewrite -linearB (orthogonal_map_norm IP IP orthogonal_u).
  apply/seteqP; split=> z.
  - move=> [y /imfsetP[x Fx equal] point_in]; subst y; exists x=> //.
    by apply/local; rewrite -image_f; exact: point_in.
  - move=> [x Fx point_in]; exists (u x); first by apply/imfsetP; exists x.
    rewrite image_f; exact: (local x z).2 point_in.
have card' : #|`F'| = #|`F|.
  rewrite /F' card_imfset; last exact: injective_u.
  apply/perm_size/uniq_perm.
  - exact: enum_finmem_uniq.
  - exact: fset_uniq.
  - by move=> x; rewrite enum_finmemE.
split; last by rewrite weight cones.
constructor.
- exact: (offset_target_bounds valid).
- exact: (offset_radius_sum valid).
- by rewrite -cardfs_eq0 card' cardfs_eq0; exact: (offset_centres_nonempty valid).
- by rewrite card'; exact: (offset_centres_cardinal valid).
- move=> y /imfsetP[x Fx equal]; subst y.
  by rewrite image_f !distance_zero; exact: (bounded x Fx).
- move=> x y /imfsetP[z Fz equal_z] /imfsetP[w Fw equal_w]; subst x y.
  rewrite slope_at -linearB (orthogonal_map_norm IP IP orthogonal_u).
  exact: (centre_slope z w Fz Fw).
- move=> x y /imfsetP[z Fz equal_z] /imfsetP[w Fw equal_w]; subst x y.
  rewrite !image_f slope_at -linearB (orthogonal_map_norm IP IP orthogonal_u).
  exact: (image_slope z w Fz Fw).
- move=> y /imfsetP[x Fx equal]; subst y; rewrite image_f -linearB aligns.
  have [length tangent] := displacement x Fx.
  by rewrite (orthogonal_map_norm IP IP orthogonal_u) tangent.
- exact: (@menne_3_11_orthogonal_integral_varifold R n k.+1 u orthogonal_u V (offset_integral_varifold valid)).
- rewrite (@menne_3_11_orthogonal_pushforward R n k.+1 u orthogonal_u V (offset_integral_varifold valid).1)
    /measure_pushforward preimage_setT; exact: (offset_mass_bound valid).
- by move=> p pr; rewrite weight balls; exact: (lower p pr).
- have open_U : open (U F' 1) by apply: bigcup_open=> x _; exact: metric_open_ball_open.
  have estimate := @menne_3_11_orthogonal_open_variation R n k.+1 u orthogonal_u V (U F' 1)
    (offset_integral_varifold valid).1 open_U.
  by rewrite balls in estimate; exact: le_trans estimate (offset_variation_bound valid).
- move=> g compact_g unit_g.
  rewrite (menne_3_11_aligned_tilt (offset_integral_varifold valid).1 compact_g).
  have immersion := @menne_3_11_orthogonal_immersion R n u orthogonal_u.
  have continuous_FG := @image_bundle_map_continuous R n k.+1 u DF
    (immersion_class_one immersion) (immersion_injective immersion).
  have proper_FG := @image_bundle_map_proper R n k.+1 u DF
    (immersion_class_one immersion) (immersion_injective immersion) (immersion_proper immersion).
  exact: (tilt (fun z => g (FG z)) (@compactly_supported_compose R GB GB FG continuous_FG proper_FG g compact_g)
    (fun z => unit_g (FG z))).
Qed.

End MultilayerAlignOffsetCounterexample.
