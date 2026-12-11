(** Allard (1972), 3.2(2), printed p. 430, for M = U = R^n;
    blueprint al:3.2(2).  The image of a k dimensional varifold V under
    x |-> r x, with r > 0, has weight r^k mu_r#||V||, and its integrals
    satisfy int alpha = r^k int alpha(r x,S).  The analogous translation
    identities have unit Jacobian.  Both results are deduced from the public
    3.2(1) image-varifold interface. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals
  constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  LinearBasis FiniteCoordinates Hom TensorUP EuclideanLinearMaps InnerProductUP InnerExterior
  FiniteExteriorPowers
  ExteriorGrading ExteriorMaps ExteriorMapScaling
  ExteriorOperatorEstimate ExteriorNorm ExtendedRealOrderTopology PartialFunctionUP
  PartialFunctionPostcomposition MeasureUP MeasureBasic MeasurePushforward RadonMeasureUP RadonProperPushforward
  RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel BorelFunctionUP BorelFunctionBasic
  MeasureIntegralUP MeasureUpperIntegralScale MeasureIntegralScaleLaw MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness MeasureCharacteristicIntegral MeasureFiniteCharacteristicIntegral
  MeasureScaleIntegral CharacteristicFunctionUP
  CharacteristicFunctionSealed SummableRealFunctionUP HilbertFormCompactness RealNormUP NormDifferentialUP
  NormDifferentialLinear NormDifferentialArithmetic NormClassOneUP NormClassOneLaws NormClassOneLinear
  NormOpenDomainLaws ProperMapUP
  HomeomorphismUP EquivariantPushforward RealMetricBackground.
From Federer Require Import GrassmannSubspaces.
From Allard Require Import AllardVarifolds AllardGrassmannSubspaces AllardJacobians
  AllardImageVarifold.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section VarifoldScalings.
Variable R : realType.
Variables n k : nat.
Local Notation Rn := (R_n R n).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation hbn := (@coordinate_basisP R n).
Local Notation NX := (inner_norm hBn).
Local Notation hNX := (inner_norm_real_norm hBn).
Local Notation RnM := (inner_metric_space hBn).
Local Notation GA := (projection_grassmann R n k).
Local Notation GB := (grassmann_bundle R n k).
Local Notation ident := (hom_of_linear (linear_id Rn)).

(** Source for [varifold_homothety]: Allard 3.2(2), p. 430: the map mu_r
    sending x to r x on R^n. Definition. *)
Definition varifold_homothety (r : R) (x : Rn) : Rn := r *: x.

(** Source for [varifold_homothety_differential]: Allard 3.2(2), p. 430:
    D mu_r(x) = r id_Rn, independently of x. Definition. *)
Definition varifold_homothety_differential (r : R) (x : Rn) : Hom Rn Rn := r *: ident.

(** Source for [varifold_translation]: Allard 3.2(2), p. 430: the map
    tau_a sending x to x + a on R^n. Definition. *)
Definition varifold_translation (a x : Rn) : Rn := x + a.

(** Source for [varifold_translation_differential]: Allard 3.2(2), p. 430:
    D tau_a(x) = id_Rn, independently of x. Definition. *)
Definition varifold_translation_differential (a x : Rn) : Hom Rn Rn := ident.

(** Source for [varifold_homothety_class_one]: Allard 3.2(2), p. 430:
    mu_r is of class 1 with differential r id_Rn. Supporting lemma. *)
Lemma varifold_homothety_class_one (r : R) :
  is_norm_class_one_field NX NX setT (varifold_homothety r)
    (varifold_homothety_differential r).
Proof.
have hI : norm_bounded_linear NX NX ident.
  exists (1 : R)%R; split; first exact: ler01.
  by move=> v; change (NX v <= (1 : R) * NX v)%R; rewrite mul1r.
have hb : norm_bounded_linear NX NX (varifold_homothety_differential r 0).
  exact: (@norm_bounded_linear_scale R Rn Rn NX NX hNX ident r hI).
apply: (@norm_class_one_linear_field R Rn Rn NX NX hNX hNX setT
  (varifold_homothety_differential r 0))=> //.
by move=> x _; exact: norm_full_domain_interior.
Qed.

(** Source for [varifold_translation_class_one]: Allard 3.2(2), p. 430:
    tau_a is of class 1 with differential id_Rn. Supporting lemma. *)
Lemma varifold_translation_class_one (a : Rn) :
  is_norm_class_one_field NX NX setT (fun x => varifold_translation a x)
    (varifold_translation_differential a).
Proof.
have hI : norm_bounded_linear NX NX ident.
  exists (1 : R)%R; split; first exact: ler01.
  by move=> v; change (NX v <= (1 : R) * NX v)%R; rewrite mul1r.
have hc := @norm_class_one_linear_field R Rn Rn NX NX hNX hNX setT ident
  (fun x _ => norm_full_domain_interior NX x) hI.
have hca := @norm_class_one_constant_field R Rn Rn NX NX hNX hNX setT a
  (fun x _ => norm_full_domain_interior NX x).
have hd (x : Rn) (_ : True) : has_norm_differential NX NX setT
    (fun y => varifold_translation a y) x ident.
  have h := @norm_differential_add R Rn Rn NX NX hNX setT (fun y : Rn => y)
    (fun _ : Rn => a) x ident (0 : Hom Rn Rn)%R
    (norm_class_one_differential hc Logic.I)
    (norm_class_one_differential hca Logic.I).
  by rewrite addr0 in h.
constructor=> //.
- exact: (norm_everywhere_differentiable_class_zero hNX hd).
- move=> x _ e he; exists (1 : R)%R; split; first exact: ltr01.
  move=> h _ _ v; rewrite subrr hom_zeroE (real_seminorm_zero hNX.1).
  apply: mulr_ge0; first exact: ltW he.
  exact: real_seminorm_nonnegative hNX.1 v.
Qed.

(** Source for [varifold_homothety_homeomorphism]: Allard 3.2(2), p. 430:
    a positive homothety and its reciprocal form a homeomorphism.
    Supporting lemma. *)
Lemma varifold_homothety_homeomorphism (r : R) : (0 < r)%R ->
  @is_homeomorphism_with_inverse RnM RnM
    (fun x => varifold_homothety r x) (fun x => varifold_homothety r^-1 x).
Proof.
move=> hr; have hr0 : (r != 0)%R by rewrite gt_eqF.
have hc (c : R) : continuous (fun x : RnM => (varifold_homothety c x : RnM)).
  exact: (class_one_continuous (varifold_homothety_class_one c)).
constructor.
- exact: (hc r).
- apply: hc.
- by move=> x; rewrite /varifold_homothety scalerA mulVf ?gt_eqF // scale1r.
- by move=> x; rewrite /varifold_homothety scalerA mulfV ?gt_eqF // scale1r.
Qed.

(** Source for [varifold_translation_homeomorphism]: Allard 3.2(2), p. 430:
    tau_a and tau_{-a} form a homeomorphism. Supporting lemma. *)
Lemma varifold_translation_homeomorphism (a : Rn) :
  @is_homeomorphism_with_inverse RnM RnM
    (fun x => varifold_translation a x) (fun x => varifold_translation (-a) x).
Proof.
have hc (b : Rn) : continuous (fun x : RnM => (varifold_translation b x : RnM)).
  exact: (class_one_continuous (varifold_translation_class_one b)).
constructor=> //.
- by move=> x; rewrite /varifold_translation -addrA addrN addr0.
- by move=> x; rewrite /varifold_translation -addrA addNr addr0.
Qed.

(** Source for [varifold_homothety_immersion]: Allard 3.2(1)–(2), p. 430:
    positive homotheties satisfy the class-one, injectivity and properness
    hypotheses of the image-varifold theorem. Supporting lemma. *)
Lemma varifold_homothety_immersion (r : R) : (0 < r)%R ->
  is_proper_class_one_immersion (varifold_homothety r)
    (varifold_homothety_differential r).
Proof.
move=> hr; have hr0 : (r != 0)%R by rewrite gt_eqF.
constructor.
- exact: varifold_homothety_class_one.
- move=> x u v /= huv; exact: (scalerI hr0 huv).
- apply: homeomorphism_with_inverse_proper.
  exact: varifold_homothety_homeomorphism.
Qed.

(** Source for [varifold_translation_immersion]: Allard 3.2(1)–(2), p. 430:
    translations satisfy the class-one, injectivity and properness
    hypotheses of the image-varifold theorem. Supporting lemma. *)
Lemma varifold_translation_immersion (a : Rn) :
  is_proper_class_one_immersion (fun x => varifold_translation a x)
    (varifold_translation_differential a).
Proof.
constructor.
- exact: varifold_translation_class_one.
- by move=> x u v /= huv.
- apply: homeomorphism_with_inverse_proper.
  exact: varifold_translation_homeomorphism.
Qed.

(** Source for [scalar_differential_jacobian]: Allard 2.4 and 3.2(2),
    pp. 422, 430: ||wedge_k((r id) o S)|| = |r|^k for every orthogonal
    projector S of rank k. The proof applies Allard 2.4 to an orthonormal
    frame and scales its unit exterior product. This includes k = 0. *)
Lemma scalar_differential_jacobian (r : R) (z : GB) :
  image_bundle_jacobian (varifold_homothety_differential r) z = (`|r| ^+ k)%R.
Proof.
have [u [hu hSu]] := projection_grassmann_frame z.2.
rewrite /image_bundle_jacobian hSu (@allard_2_4 R n n k _ u hu) //.
pose w := e_lambda u (ord_tuple k).
have hprod (M : Hom Rn Rn) :
    exterior_power_map (hom_as_linear M) k w = e_lambda (fun i => M (u i)) (ord_tuple k).
  by rewrite /w exterior_map_indexed_product.
have hscale : exterior_power_map
    (hom_as_linear (varifold_homothety_differential r z.1)) k w = r ^+ k *: w.
  have hg (v : Rn) : hom_as_linear (varifold_homothety_differential r z.1) v =
      r *: hom_as_linear ident v.
    by [].
  rewrite (@exterior_power_map_scale R Rn Rn (hom_as_linear ident)
    (hom_as_linear (varifold_homothety_differential r z.1)) r hg k w).
  have hid : hom_as_linear ident =1 linear_id Rn by [].
  by rewrite (@exterior_power_map_ext R Rn Rn (hom_as_linear ident)
    (linear_id Rn) hid k w) exterior_power_map_identity.
rewrite -hprod hscale exterior_norm_scale (orthonormal_product_unit_norm
  (euclidean_two_nonzero R) hBn hu) mulr1 normrX.
done.
Qed.

(** Source for [homothety_image_jacobian]: Allard 3.2(2), p. 430: for r > 0,
    the Jacobian factor of mu_r is the constant r^k. Direct consequence of
    [scalar_differential_jacobian]. *)
Lemma homothety_image_jacobian (r : R) (z : GB) : (0 < r)%R ->
  image_bundle_jacobian (varifold_homothety_differential r) z = (r ^+ k)%R.
Proof. by move=> hr; rewrite scalar_differential_jacobian ger0_norm ?ltW. Qed.

(** Source for [translation_image_jacobian]: Allard 3.2(2), p. 430: the
    Jacobian factor of tau_a is one. Direct consequence of
    [scalar_differential_jacobian] with r = 1. *)
Lemma translation_image_jacobian (a : Rn) (z : GB) :
  image_bundle_jacobian (varifold_translation_differential a) z = (1 : R)%R.
Proof.
have h := scalar_differential_jacobian (1 : R) z.
by rewrite normr1 expr1n /varifold_translation_differential /varifold_homothety_differential
  scale1r in h.
Qed.

(** Source for [homothety_image_plane]: Allard 3.2(2), p. 430: for r > 0,
    (mu_r)_natural leaves the Grassmann plane S unchanged, since r id maps
    im S onto itself. Supporting lemma. *)
Lemma homothety_image_plane (r : R) (z : GB) : (0 < r)%R ->
  projection_grassmann_image (varifold_homothety_differential r z.1) z.2 = z.2.
Proof.
move=> hr; have hr0 : (r != 0)%R by rewrite gt_eqF.
have hinj := immersion_injective (varifold_homothety_immersion hr).
have him : @projector_subspace R n k
    (projection_grassmann_image (varifold_homothety_differential r z.1) z.2) =
    @projector_subspace R n k z.2.
  apply: grassmann_ext=> y; rewrite !projector_subspaceE.
  change ((exists w, (set_val
    (image_bundle_map (varifold_homothety r) (varifold_homothety_differential r) z).2 :
    Hom Rn Rn) w = y) <-> (exists x, (set_val z.2 : Hom Rn Rn) x = y)).
  rewrite (@image_bundle_map_plane R n k (varifold_homothety r)
    (varifold_homothety_differential r) z y hinj).
  change ((exists x, r *: (set_val z.2 : Hom Rn Rn) x = y) <->
    (exists x, (set_val z.2 : Hom Rn Rn) x = y)).
  split=> [[x hx]|[x hx]].
  - by exists (r *: x); rewrite linearZ.
  - by exists (r^-1 *: x); rewrite linearZ scalerA mulfV ?gt_eqF // scale1r.
have h := congr1 (@subspace_projector R n k) him.
by rewrite !subspace_projectorK in h.
Qed.

(** Source for [translation_image_plane]: Allard 3.2(2), p. 430: tau_a
    leaves the Grassmann plane S unchanged. Supporting lemma. *)
Lemma translation_image_plane (a : Rn) (z : GB) :
  projection_grassmann_image (varifold_translation_differential a z.1) z.2 = z.2.
Proof.
have hinj := immersion_injective (varifold_translation_immersion a).
have him : @projector_subspace R n k
    (projection_grassmann_image (varifold_translation_differential a z.1) z.2) =
    @projector_subspace R n k z.2.
  apply: grassmann_ext=> y; rewrite !projector_subspaceE.
  change ((exists w, (set_val
    (image_bundle_map (fun x => varifold_translation a x)
      (varifold_translation_differential a) z).2 : Hom Rn Rn) w = y) <->
    (exists x, (set_val z.2 : Hom Rn Rn) x = y)).
  by rewrite (@image_bundle_map_plane R n k (fun x => varifold_translation a x)
    (varifold_translation_differential a) z y hinj).
have h := congr1 (@subspace_projector R n k) him.
by rewrite !subspace_projectorK in h.
Qed.

(** Source for [homothety_image_bundle_map]: Allard 3.2(2), p. 430:
    (mu_r)_natural(x,S) = (r x,S). Direct formalisation. *)
Lemma homothety_image_bundle_map (r : R) (z : GB) : (0 < r)%R ->
  image_bundle_map (varifold_homothety r) (varifold_homothety_differential r) z =
    (varifold_homothety r z.1, z.2).
Proof. by move=> hr; rewrite /image_bundle_map homothety_image_plane. Qed.

(** Source for [translation_image_bundle_map]: Allard 3.2(2), p. 430:
    (tau_a)_natural(x,S) = (x+a,S). Direct formalisation. *)
Lemma translation_image_bundle_map (a : Rn) (z : GB) :
  image_bundle_map (fun x => varifold_translation a x) (varifold_translation_differential a) z =
    ((z.1 + a)%R, z.2).
Proof. by rewrite /image_bundle_map translation_image_plane. Qed.

End VarifoldScalings.

Section ScaledRadon.
Variable R : realType.
Variable X : topologicalType.

(** Source for [measure_scale_radon]: Allard 3.2(2), p. 430, uses the Radon
    measure r^k mu_r#||V||.  Supporting general lemma: multiplication of a
    Radon measure by a positive real preserves every Radon property, with
    regularity transferred through multiplication by c^-1. *)
Lemma measure_scale_radon (mu : set X -> \bar R) (c : R) :
  is_measure mu -> is_radon_measure mu -> (0 < c)%R ->
  is_radon_measure (measure_scale c mu).
Proof.
move=> hm hr hc.
have hci : (0 < c^-1)%R by rewrite invr_gt0.
have hcE : (0 <= c%:E)%E by rewrite lee_fin ltW.
have hciE : (0 <= c^-1%:E)%E by rewrite lee_fin ltW.
constructor.
- exact: radon_hausdorff hr.
- exact: radon_locally_compact hr.
- move=> K hK; apply/(@measure_scale_finite R X mu hm c hc K).
  exact: (radon_compact_finite hr hK).
- move=> U hU; exact: (@measure_scale_measurable R X mu hm c U
    (radon_open_measurable hr hU)).
- move=> U hU d hd; change (c%:E * mu U <= d).
  have hbound : mu U <= c^-1%:E * d.
    apply: (radon_inner_least hr hU)=> K hK hKU.
    have hk := hd K hK hKU.
    have hh := lee_wpmul2l hciE hk.
    rewrite /measure_scale in hh.
    rewrite muleA -EFinM mulVf ?gt_eqF // mul1e in hh.
    exact hh.
  have hh := lee_wpmul2l hcE hbound.
  by rewrite muleA -EFinM mulfV ?gt_eqF // mul1e in hh.
- move=> A d hd; change (d <= c%:E * mu A).
  have hbound : c^-1%:E * d <= mu A.
    apply: (radon_outer_greatest hr)=> U hU hAU.
    have hu := hd U hU hAU.
    have hh := lee_wpmul2l hciE hu.
    rewrite /measure_scale in hh.
    rewrite muleA -EFinM mulVf ?gt_eqF // mul1e in hh.
    exact hh.
  have hh := lee_wpmul2l hcE hbound.
  by rewrite muleA -EFinM mulfV ?gt_eqF // mul1e in hh.
Qed.

End ScaledRadon.

Section AffineImageReduction.
Variable R : realType.
Variables n k : nat.
Local Notation Rn := (R_n R n).
Local Notation RnM := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).

(** Source for [image_varifold_affine_weight]: Allard 3.2(1)–(2), p. 430.
    If F_natural(x,S) = (T x,S) and the Jacobian is a positive constant c,
    then ||F#V|| = c T#||V||.  The proof applies 3.2(1) to characteristic
    functions of the source and target cylinders, uses Federer's positive
    scaling of integrals, and extends the open-set identity by Radon outer
    regularity. *)
Lemma image_varifold_affine_weight (F : Rn -> Rn) (DF : Rn -> Hom Rn Rn)
    (T : RnM -> RnM) (c : R) (V : set GB -> \bar R) :
  is_varifold V -> is_proper_class_one_immersion F DF -> (0 < c)%R ->
  (forall z : GB, image_bundle_map F DF z = (T z.1, z.2)) ->
  (forall z : GB, image_bundle_jacobian DF z = c) ->
  continuous T -> is_radon_measure (measure_pushforward T (varifold_weight V)) ->
  varifold_weight (image_varifold F DF V) =
    measure_scale c (measure_pushforward T (varifold_weight V)).
Proof.
move=> hV hF hc hmap hJ hTc hTR.
have hVm : is_measure V := varifold_measure hV.
have hVr : is_radon_measure V := varifold_radon hV.
have hW : is_measure (varifold_weight V) /\ is_radon_measure (varifold_weight V) :=
  allard_3_1 hV.
have hTm : is_measure (measure_pushforward T (varifold_weight V)) :=
  @measure_pushforward_is_measure R RnM RnM T (varifold_weight V) hW.1.
have hSm : is_measure (measure_scale c (measure_pushforward T (varifold_weight V))) :=
  measure_scale_is_measure hTm hc.
have hSr : is_radon_measure (measure_scale c (measure_pushforward T (varifold_weight V))) :=
  measure_scale_radon hTm hTR hc.
have hIV : is_varifold (image_varifold F DF V) := allard_3_2_1_varifold hV hF.
have hIW := allard_3_1 hIV.
have hopen (A : set RnM) (hA : open A) : varifold_weight (image_varifold F DF V) A =
    measure_scale c (measure_pushforward T (varifold_weight V)) A.
  pose B0 : set GB := [set z | A (T z.1)].
  pose B1 : set GB := [set z | A z.1].
  pose s := @CharacteristicFunction.value R GB B1.
  pose s0 := @CharacteristicFunction.value R GB B0.
  have hs : is_characteristic_function B1 s := @CharacteristicFunction.laws R GB B1.
  have hs0 : is_characteristic_function B0 s0 := @CharacteristicFunction.laws R GB B0.
  have hB0o : open B0.
    have hcont : continuous (fun z : GB => T z.1).
      move=> z; exact: (@continuous_comp GB RnM RnM (@grassmann_bundle_point R n k) T z
        (@grassmann_bundle_point_continuous R n k z) (hTc z.1)).
    exact: (proj1 (continuousP _) hcont A hA).
  have hB1o : open B1.
    exact: (proj1 (continuousP _) (@grassmann_bundle_point_continuous R n k) A hA).
  have hB0b : borel_set B0 := open_borel_set hB0o.
  have hB1b : borel_set B1 := open_borel_set hB1o.
  have hB0m : measure_measurable V B0 :=
    borel_regular_borel_measurable hVm (radon_borel_regular hVm hVr) hB0b.
  have hcomp : is_characteristic_function B0 (fun z => s (image_bundle_map F DF z)).
    constructor.
    - move=> z hz.
      have hb : B1 (image_bundle_map F DF z) by rewrite hmap; exact hz.
      exact: (characteristic_on_set hs hb).
    - move=> z hz.
      have hb : ~ B1 (image_bundle_map F DF z).
        move=> hb; apply: hz; by rewrite hmap in hb.
      exact: (characteristic_off_set hs hb).
  have hsmap (z : GB) : s (image_bundle_map F DF z) = s0 z.
    exact: (characteristic_function_unique hcomp hs0 z).
  have hgraph z y : partial_function_graph (real_total_integrand
      (fun z : GB => (s (image_bundle_map F DF z) * image_bundle_jacobian DF z)%R)) z y <->
    partial_function_graph (real_total_integrand (fun z : GB => (c * s0 z)%R)) z y.
    by rewrite !real_total_integrand_graph hsmap hJ mulrC.
  have hi := @allard_3_2_1 R n k F DF V B1 s hV hF hB1b hs.
  have hi0 := @measure_positive_characteristic_integral R GB V hVm B0 s0 c hs0 hB0m hc.
  have hi1 : is_measure_integral V (real_total_integrand
      (fun z : GB => (s (image_bundle_map F DF z) * image_bundle_jacobian DF z)%R))
      (c%:E * V B0).
    exact: (measure_integral_graph_equivalent (fun z y => iff_sym (hgraph z y)) hi0).
  exact: (measure_integral_unique hi hi1).
apply: funext=> A; apply/eqP; rewrite eq_le; apply/andP; split.
- apply: (@radon_outer_greatest R RnM
    (measure_scale c (measure_pushforward T (varifold_weight V))) hSr A
    (varifold_weight (image_varifold F DF V) A))=> U hU hAU.
  have hm := @measure_mono R RnM (varifold_weight (image_varifold F DF V)) hIW.1 A U hAU.
  by rewrite (hopen U hU) in hm.
- apply: (@radon_outer_greatest R RnM (varifold_weight (image_varifold F DF V)) hIW.2 A
    (measure_scale c (measure_pushforward T (varifold_weight V)) A))=> U hU hAU.
  have hm := @measure_mono R RnM
    (measure_scale c (measure_pushforward T (varifold_weight V))) hSm A U hAU.
  by rewrite -(hopen U hU) in hm.
Qed.

(** Source for [image_varifold_affine_integral]: Allard 3.2(1)–(2),
    p. 430.  If F_natural(x,S) = (T x,S) and the Jacobian is a positive
    constant c, then int alpha dF#V = c int alpha(T x,S)dV.  The statement
    uses the image integral at c*a and the source integral at a, retaining
    definedness and infinite integral values. *)
Lemma image_varifold_affine_integral (F : Rn -> Rn) (DF : Rn -> Hom Rn Rn)
    (T : RnM -> RnM) (c : R) (V : set GB -> \bar R) (alpha : GB -> R) (a : \bar R) :
  is_varifold V -> is_proper_class_one_immersion F DF -> (0 < c)%R ->
  (forall z : GB, image_bundle_map F DF z = (T z.1, z.2)) ->
  (forall z : GB, image_bundle_jacobian DF z = c) ->
  continuous (alpha : GB -> real_line_metric R) ->
  is_measure_integral (image_varifold F DF V) (real_total_integrand alpha) (c%:E * a) <->
    is_measure_integral V (real_total_integrand (fun z : GB => alpha (T z.1, z.2))) a.
Proof.
move=> hV hF hc hmap hJ ha; have hVm : is_measure V := varifold_measure hV.
have hc0 : (c != 0)%R by rewrite gt_eqF.
pose f := real_total_integrand (fun z : GB => alpha (T z.1, z.2)).
have hgraph z y : partial_function_graph (partial_extended_function_scale c f) z y <->
    partial_function_graph (real_total_integrand
      (fun z : GB => (alpha (image_bundle_map F DF z) * image_bundle_jacobian DF z)%R)) z y.
  rewrite /f real_total_scale_embedding_graph !real_total_integrand_graph hmap hJ.
  by rewrite mulrC.
have hi := @allard_3_2_1_continuous_integral R n k F DF V alpha hV hF ha (c%:E * a).
have hs := @measure_integral_nonzero_scale_iff R GB V hVm c f a hc0.
etransitivity; first exact: hi.
split=> h.
- apply: (proj1 hs).
  exact: (measure_integral_graph_equivalent (fun z y => iff_sym (hgraph z y)) h).
- have hscaled : is_measure_integral V (partial_extended_function_scale c f) (c%:E * a) :=
    (proj2 hs) h.
  exact: (measure_integral_graph_equivalent hgraph hscaled).
Qed.

End AffineImageReduction.

Section PrincipalResults.
Variable R : realType.
Variables n k : nat.
Local Notation Rn := (R_n R n).
Local Notation hBn := (@euclidean_inner_productP R n).
Local Notation RnM := (inner_metric_space hBn).
Local Notation GB := (grassmann_bundle R n k).

(** Source for [allard_3_2_2]: Allard 3.2(2), p. 430; blueprint
    al:3.2(2), for M = U = R^n.  If V is a k dimensional varifold and r > 0,
    then ||(mu_r)#V|| = r^k (mu_r)#||V|| and int alpha d((mu_r)#V) =
    r^k int alpha(r x,S)dV for every continuous real-valued alpha.  The
    integral clause puts the image integral at (r^k)*a and the source
    integral at a. *)
Theorem allard_3_2_2 (r : R) (V : set GB -> \bar R) :
  is_varifold V -> (0 < r)%R ->
  varifold_weight (image_varifold (varifold_homothety r)
      (varifold_homothety_differential r) V) =
    measure_scale (r ^+ k) (measure_pushforward
      (fun x : RnM => (varifold_homothety r x : RnM)) (varifold_weight V)) /\
  forall alpha : GB -> R, continuous (alpha : GB -> real_line_metric R) -> forall a : \bar R,
    is_measure_integral (image_varifold (varifold_homothety r)
      (varifold_homothety_differential r) V) (real_total_integrand alpha) ((r ^+ k)%:E * a) <->
    is_measure_integral V (real_total_integrand
      (fun z : GB => alpha (varifold_homothety r z.1, z.2))) a.
Proof.
move=> hV hr; have hF := @varifold_homothety_immersion R n r hr.
have hH := @varifold_homothety_homeomorphism R n r hr.
have hmap (z : GB) : image_bundle_map (varifold_homothety r)
    (varifold_homothety_differential r) z = (varifold_homothety r z.1, z.2) :=
  @homothety_image_bundle_map R n k r z hr.
have hj (z : GB) : image_bundle_jacobian (varifold_homothety_differential r) z = (r ^+ k)%R :=
  @homothety_image_jacobian R n k r z hr.
have hc : (0 < r ^+ k)%R by rewrite exprn_gt0.
have hTc : continuous (fun x : RnM => (varifold_homothety r x : RnM)) :=
  homeomorphism_continuous hH.
have hTp : is_proper_map (fun x : RnM => (varifold_homothety r x : RnM)) :=
  homeomorphism_with_inverse_proper hH.
have hW := allard_3_1 hV.
have hTR : is_radon_measure (measure_pushforward
    (fun x : RnM => (varifold_homothety r x : RnM)) (varifold_weight V)).
  exact: (@proper_continuous_radon_pushforward R RnM RnM (varifold_weight V) hW.1 hW.2
    (fun x : RnM => (varifold_homothety r x : RnM))
    (@euclidean_metric_hausdorff R n) (@euclidean_metric_locally_compact R n) hTc hTp).
split.
- exact: (@image_varifold_affine_weight R n k (varifold_homothety r)
    (varifold_homothety_differential r)
    (fun x : RnM => (varifold_homothety r x : RnM)) (r ^+ k)%R V
    hV hF hc hmap hj hTc hTR).
- move=> alpha ha a; exact: (@image_varifold_affine_integral R n k (varifold_homothety r)
    (varifold_homothety_differential r)
    (fun x : RnM => (varifold_homothety r x : RnM)) (r ^+ k)%R V alpha a
    hV hF hc hmap hj ha).
Qed.

(** Source for [allard_3_2_2_translation]: Allard 3.2(2), p. 430;
    blueprint al:3.2(2), for M = U = R^n.  Translations preserve the weight:
    ||(tau_a)#V|| = (tau_a)#||V||.  The corresponding integral formula is
    int alpha d((tau_a)#V) = int alpha(x+a,S)dV. *)
Theorem allard_3_2_2_translation (a0 : Rn) (V : set GB -> \bar R) :
  is_varifold V ->
  varifold_weight (image_varifold (fun x => varifold_translation a0 x)
      (varifold_translation_differential a0) V) =
    measure_pushforward (fun x : RnM => (varifold_translation a0 x : RnM))
      (varifold_weight V) /\
  forall alpha : GB -> R, continuous (alpha : GB -> real_line_metric R) -> forall a : \bar R,
    is_measure_integral (image_varifold (fun x => varifold_translation a0 x)
      (varifold_translation_differential a0) V) (real_total_integrand alpha) a <->
    is_measure_integral V (real_total_integrand
      (fun z : GB => alpha ((z.1 + a0)%R, z.2))) a.
Proof.
move=> hV; have hF := @varifold_translation_immersion R n a0.
have hH := @varifold_translation_homeomorphism R n a0.
have hmap (z : GB) : image_bundle_map (fun x => varifold_translation a0 x)
    (varifold_translation_differential a0) z = ((z.1 + a0)%R, z.2) :=
  @translation_image_bundle_map R n k a0 z.
have hj (z : GB) : image_bundle_jacobian (varifold_translation_differential a0) z = (1 : R)%R :=
  @translation_image_jacobian R n k a0 z.
have hTc : continuous (fun x : RnM => (varifold_translation a0 x : RnM)) :=
  homeomorphism_continuous hH.
have hTp : is_proper_map (fun x : RnM => (varifold_translation a0 x : RnM)) :=
  homeomorphism_with_inverse_proper hH.
have hW := allard_3_1 hV.
have hTR : is_radon_measure (measure_pushforward
    (fun x : RnM => (varifold_translation a0 x : RnM)) (varifold_weight V)).
  exact: (@proper_continuous_radon_pushforward R RnM RnM (varifold_weight V) hW.1 hW.2
    (fun x : RnM => (varifold_translation a0 x : RnM))
    (@euclidean_metric_hausdorff R n) (@euclidean_metric_locally_compact R n) hTc hTp).
have hweight : varifold_weight (image_varifold (fun x => varifold_translation a0 x)
    (varifold_translation_differential a0) V) =
  measure_scale (1 : R) (measure_pushforward
    (fun x : RnM => (varifold_translation a0 x : RnM)) (varifold_weight V)).
  exact: (@image_varifold_affine_weight R n k (fun x => varifold_translation a0 x)
    (varifold_translation_differential a0)
    (fun x : RnM => (varifold_translation a0 x : RnM)) (1 : R)%R V
    hV hF ltr01 hmap hj hTc hTR).
have hunit : measure_scale (1 : R) (measure_pushforward
    (fun x : RnM => (varifold_translation a0 x : RnM)) (varifold_weight V)) =
  measure_pushforward (fun x : RnM => (varifold_translation a0 x : RnM))
    (varifold_weight V).
  by apply: funext=> A; rewrite /measure_scale mul1e.
split; first by rewrite hunit in hweight.
move=> alpha ha a.
have hi : is_measure_integral (image_varifold (fun x => varifold_translation a0 x)
    (varifold_translation_differential a0) V) (real_total_integrand alpha) ((1 : R)%:E * a) <->
  is_measure_integral V (real_total_integrand
    (fun z : GB => alpha ((z.1 + a0)%R, z.2))) a.
  exact: (@image_varifold_affine_integral R n k (fun x => varifold_translation a0 x)
    (varifold_translation_differential a0)
    (fun x : RnM => (varifold_translation a0 x : RnM)) (1 : R)%R V alpha a
    hV hF ltr01 hmap hj ha).
by rewrite mul1e in hi.
Qed.

End PrincipalResults.
