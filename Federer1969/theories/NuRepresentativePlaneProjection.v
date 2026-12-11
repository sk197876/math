(** Federer (1969), 4.2.26, p. 430. The orthogonal projection of
    a representative supported on one affine m-plane preserves
    its ordinary and modulo-nu mass. The actual flat-current
    image is used in both directions. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormClassZeroArithmetic NormDifferentialLipschitzBound
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanHomOperator HomSpaceTopology Rademacher
  EuclideanLebesgueDimensions MeasureAlmostUP
  AffineSubspaceSpace AffinePlaneNonexpandingSection LipschitzUP
  LipschitzBasic LipschitzConstant CurrentDomain CurrentSpaces
  CurrentSupportGeometry CurrentMassSealed CurrentMassBasic
  CurrentIntegrationCriterion CurrentFiniteMassRepresentation
  NormalisedCurrentSealed
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  CurrentProperSupportDomain CurrentFlatLipschitzPushforwardSealed
  CurrentCompactMajorantApproximationUP CurrentFlatLipschitzMajorantVariation
  CurrentFlatSupportSectionRecovery
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableCurrentPushforward
  FlatChainsModNuMass FlatChainsModNuMassApprox
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureBasic MeasurePushforward MeasureDensity
  SummableRealFunctionUP
  MeasureScaleIntegral MeasureAlmostBasic FatouNullRestriction
  RadonBorelRegularity
  BorelRegularMeasureUP HausdorffMeasure HausdorffIsometricEmbedding
  CurrentDilation NormalTopCoefficient NuMassPushBound
  NuRepresentativeDefinition NuRepresentativeTopMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuNonexpandingProjection.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p m : nat.
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space (hN d)).
Local Notation IT d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation hU d := (@normal_top_base_interior R d).
Local Notation UT d := (current_domain R d setT).
Local Notation C d := (@current_space R h2 d setT (hU d) m).
Local Notation rep d :=
  (@is_integration_representable_current R h2 d m setT (hU d)).
Local Notation rect d := (@is_rectifiable_current R h2 d setT (hU d) m).
Local Notation Gamma d T hT :=
  (@CurrentOpenAmbientVariation.value R h2 d m setT (hU d) T hT).
Local Notation Mt d := (@CurrentMass.value R h2 d m setT (hU d)).
Local Notation hImage d := (fun (_ : R_n R d) (_ : True) => Logic.I).
Variable f : R_n R n -> R_n R p.
Hypothesis hLocal : @is_locally_metric_lipschitz R (XT n) (XT p) setT f.
Variable T : C n.
Hypothesis hT : @is_flat_current R h2 n m setT (hU n) T.
Local Notation Q := (@CurrentFlatLipschitzPushforward.value R h2 n p m
  setT setT (hU n) (hU p) f (hImage n) hLocal T hT).

(** Source for [nu_nonexpanding_pushforward_variation]: ambient form
    of the unit-Lipschitz case of 4.1.14, p. 371, used for the orthogonal
    projection and its section in Federer 4.2.26, p. 430. *)
Lemma nu_nonexpanding_pushforward_variation :
  (Mt n T < +oo)%E ->
  @is_metric_lipschitz_bound R (XT n) (XT p) setT f 1 ->
  exists hQ : rep p Q, forall (hS : rep n T) (B : set (XT p)),
    (Gamma p Q hQ B <= Gamma n T hS (f @^-1` B))%E.
Proof.
move=> hFin hLip.
have hSigma := @norm_class_zero_constant R (R_n R n) R^o (N n)
  (fun t : R^o => `|t|) (@scalar_absolute_value_norm R) setT 1 (hU n).
have hNormLip x y : N p (f x - f y) <= 1 * N n (x - y).
  exact: (hLip.2 x y I I).
have hMetric : @is_metric_lipschitz R (IT n) (IT p) setT f.
  apply: (@metric_lipschitz_of_bound R (IT n) (IT p) setT f 1).
  split; first exact: ler01.
  by move=> x y _ _; rewrite !inner_metric_distanceE hNormLip.
have hMaj : @is_current_ae_differential_majorant R n p setT f (fun _ => 1).
  apply: (measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R n)
    _ (@federer_3_1_6 R n p f hMetric)) => x [D hD] _.
  exists D; split; first exact: hD.
  apply: hom_operator_norm_least=> // v.
  exact: (@norm_differential_global_lipschitz_bound R (R_n R n) (R_n R p)
    (N n) (N p) (hN n) (hN p) f x D 1 hD hNormLip v).
have [_ [hQ hBound]] := @current_flat_lipschitz_majorant_variation R h2
  n p m setT setT (hU n) (hU p) f (hImage n) hLocal T hT hFin
  (fun _ => 1) hSigma hMaj.
exists hQ=> hS B.
pose mu := @NormalisedCurrent.measure R h2 n m setT (hU n) T hS.
have hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m setT (hU n) T hS).
have hm := distribution_representation_measure hBase.
have hReg := borel_regular_is_regular hm
  (radon_borel_regular hm (distribution_representation_radon hBase)).
have hDensity := @current_dilation_constant_density R (UT n) mu hm
  1 hReg ltr01.
rewrite !current_open_ambient_variation_actual /measure_pushforward.
apply: (le_trans (hBound hS hQ _) _).
change (measure_with_density mu
  (real_total_integrand (fun _ : UT n => (1 ^+ m)%R))
  (@current_map_on_domain R n p setT setT f (hImage n) @^-1`
    (@set_val (XT p) setT @^-1` B)) <=
  mu (@set_val (XT n) setT @^-1` (f @^-1` B)))%E.
by rewrite expr1n hDensity /measure_scale mul1e.
Qed.

(** Source for [nu_nonexpanding_pushforward_mass]: for the projection
    and section in Federer 4.2.26, p. 430, the unit-Lipschitz inequality
    of 4.1.14 holds for the actual current mass. *)
Lemma nu_nonexpanding_pushforward_mass : rect n T ->
  @is_metric_lipschitz_bound R (XT n) (XT p) setT f 1 ->
  (Mt p Q <= Mt n T)%E.
Proof.
move=> hRect hLip.
have [K hK] := hRect.
have hFin := rectifiable_current_finite_mass hK.
have hS := @current_finite_mass_representation R h2 n m setT (hU n)
  T hFin.
have [hQ hBound] := nu_nonexpanding_pushforward_variation hFin hLip.
have hTotal := hBound hS setT.
by rewrite preimage_setT !current_open_ambient_variation_total in hTotal.
Qed.
End NuNonexpandingProjection.

Section NuPlaneProjection.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m nu : nat.
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation XT d := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R d))).
Local Notation IT d := (inner_metric_space (@euclidean_inner_productP R d)).
Local Notation hU d := (@normal_top_base_interior R d).
Local Notation C d := (@current_space R h2 d setT (hU d) m).
Local Notation flat d := (@is_flat_current R h2 d m setT (hU d)).
Local Notation Mnu d := (@nu_mass R h2 d setT (hU d) nu m).
Local Notation Mt d := (@CurrentMass.value R h2 d m setT (hU d)).
Local Notation representative d :=
  (@nu_representative R h2 d setT (hU d) nu m).
Local Notation Gamma d T hT :=
  (@CurrentOpenAmbientVariation.value R h2 d m setT (hU d) T hT).
Local Notation hImage d := (fun (_ : R_n R d) (_ : True) => Logic.I).
Variable T : C n.
Variable A : set (R_n R n).

(** Source for [federer_4_2_26_representative_affine_plane_mass]: the
    single m-plane case of Federer 4.2.26, p. 430, by the orthogonal
    section and retraction of 4.1.32, p. 393, the support recovery
    of 4.1.15, p. 373, and the top-dimensional calculation. *)
Theorem federer_4_2_26_representative_affine_plane_mass :
  (0 < nu)%N -> representative n T ->
  @is_affine_subspace_dim R (R_n R n) m A ->
  @current_support R h2 n setT (hU n) m T `<=` A -> Mnu n T = Mt n T.
Proof.
move=> hNu hRep hA hSup.
have [f [g [_ [_ [hgf [hRange [hIso hNonexpanding]]]]]]] :=
  @affine_plane_nonexpanding_section_exists R n m A hA.
have hLipF : @is_metric_lipschitz_bound R (XT m) (XT n) setT f 1.
  split; first exact: ler01.
  by move=> x y _ _; rewrite !real_norm_metric_distanceE mul1r hIso.
have hLipG : @is_metric_lipschitz_bound R (XT n) (XT m) setT g 1.
  split; first exact: ler01.
  by move=> x y _ _; rewrite !real_norm_metric_distanceE mul1r hNonexpanding.
pose hFL := @metric_lipschitz_is_local R (XT m) (XT n) setT f
  (@metric_lipschitz_of_bound R (XT m) (XT n) setT f 1 hLipF).
pose hGL := @metric_lipschitz_is_local R (XT n) (XT m) setT g
  (@metric_lipschitz_of_bound R (XT n) (XT m) setT g 1 hLipG).
have hRect := hRep.1.
have [K hK] := hRect.
have hFin := rectifiable_current_finite_mass hK.
have hTIF := rectifiable_current_is_integral_flat hRect.
have hTF : flat n T := integral_flat_current_is_flat hTIF.
pose P := @CurrentFlatLipschitzPushforward.value R h2 n m m setT setT
  (hU n) (hU m) g (hImage n) hGL T hTF.
pose hPF := (@CurrentFlatLipschitzPushforward.laws R h2 n m m setT setT
  (hU n) (hU m) g (hImage n) hGL T hTF).1.
have hPRect : @is_rectifiable_current R h2 m setT (hU m) m P.
  eexists; exact: (@rectifiable_current_lipschitz_pushforward R h2 n m m
    setT setT (hU n) (hU m) g (hImage n) hGL K T hTF hK).
pose Q := @CurrentFlatLipschitzPushforward.value R h2 m n m setT setT
  (hU m) (hU n) f (hImage m) hFL P hPF.
have hRecover : Q = T.
  apply: (@current_flat_support_section_recovery R h2 n m m setT setT
    (hU n) (hU m) g f (hImage n) (hImage m) hGL hFL T hTF).
  move=> x hx.
  have [y <-] := (hRange x).2 (hSup x hx).
  by rewrite hgf.
have hPRep : representative m P.
  split; first exact: hPRect.
  have [hP hBound] := @nu_nonexpanding_pushforward_variation R h2 n m m
    g hGL T hTF hFin hLipG.
  exists hP=> B.
  have [hS _] := hRep.2.
  have hm := @current_open_ambient_variation_measure R h2 n m setT
    (hU n) T hS.
  have hNull : Gamma n T hS (~` A) = 0%E.
    apply: (measure_null_subset hm _
      (@current_open_ambient_variation_carried R h2 n m setT (hU n) T hS)).
    by move=> x hx hs; exact: hx (hSup x hs).
  have hSet : (g @^-1` B) `&` A = f @` B.
    apply/seteqP; split.
    - move=> x [hx hAx]; have [y hy] := (hRange x).2 hAx.
      exists y; last exact: hy.
      change (B (g x)) in hx.
      by rewrite -hy hgf in hx.
    - move=> x [y hy <-]; split.
      + change (B (g (f y))); by rewrite hgf.
      + apply: (hRange (f y)).1; by exists y.
  have hEqual := @measure_conull_intersection_value R (XT n)
    (Gamma n T hS) hm A (g @^-1` B) hNull.
  have hDist (x y : IT m) : mdist (f x : IT n) (f y) = mdist x y.
    by rewrite !inner_metric_distanceE hIso.
  have hHaus := @hausdorff_isometric_embedding_invariance R (IT m) (IT n)
    f g hgf hDist m B.
  apply: (le_trans (hBound hS B)).
  rewrite -hEqual hSet -hHaus.
  exact: (@nu_representative_bound R h2 n setT (hU n) nu m T hRep hS _).
have hTop := @federer_4_2_26_representative_top_mass R h2 m nu P hNu hPRep.
have hOrd : (Mt n T <= Mt m P)%E.
  rewrite -hRecover.
  exact: (@nu_nonexpanding_pushforward_mass R h2 m n m f hFL P hPF
    hPRect hLipF).
have hMod := @federer_4_2_26_mass_pushforward_bound R h2 n m setT setT
  (hU n) (hU m) g (hImage n) hGL nu m T hTF 1 hTIF hLipG.
have hUpper := @nu_mass_le_rect_mass R h2 n setT (hU n) nu K m T hK.
apply/eqP; rewrite eq_le hUpper /=.
apply: (le_trans hOrd).
change (is_true (Mnu m P <= ((1 : R) ^+ m)%:E * Mnu n T)%E)
  in hMod.
by rewrite hTop expr1n mul1e in hMod.
Qed.
End NuPlaneProjection.
