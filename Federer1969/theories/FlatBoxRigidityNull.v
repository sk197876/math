(** Federer (1969), 4.2.3, p. 399, first proposition: if
    X in F_m(R^n), M(X)<oo, H^m(spt X)=0 and spt X lies in the
    union of a finite family of m dimensional affine subspaces
    of R^n, then X=0. Federer's proof: by 4.1.18 and the
    second corollary of 4.1.15, X restricted to E vanishes for
    every m dimensional affine subspace E. Here a plane E is
    parametrised by an affine f with affine left inverse g
    (4.1.15); for every compact K in E the flat restriction
    S=X restricted to K (4.1.17) satisfies S=f#(g#S), and g#S is
    a top-dimensional flat current with Lebesgue null support,
    hence zero by 4.1.18. Inner regularity gives ||X||(E)=0. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormRegularityOperations NormClassOneUP
  NormLocalLipschitzScalarProduct InnerNorm HilbertFormCompactness InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct AffineMaps AffineSubspaceSpace
  AffinePlaneLipschitzSection EuclideanAffineSmooth LipschitzUP
  MetricLocalLipschitzComposition CurrentDomain CurrentSpaces FlatCurrentsUP
  CurrentIntegrationCriterion NormalisedCurrentSealed CurrentMassSealed
  CurrentMassBasic CurrentMassFiniteAlgebra CurrentMassRepresentation
  CurrentMassZeroDetection
  CurrentFiniteMassRepresentation CurrentMeasurableRestriction
  CurrentMeasurableRestrictionVariation CurrentSlicesUP
  CurrentFlatCompactMeasurableRestriction
  CurrentCompactMeasurableRestrictionSupport
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzComposition CurrentFlatIdentityPushforward
  CurrentFlatLipschitzSupportAgreement CurrentFlatPushforwardZero
  CurrentTopFlatNullSupport AffinePlaneCurrentRestriction
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationUP
  CurrentOpenAmbientVariationLaws
  ClassOneDomainNullImage EuclideanHausdorffLebesgue EuclideanLebesgueDimensions
  HausdorffMeasure DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP MeasureUP MeasureBasic
  MeasureAlmostBasic MeasureFiniteUnionBound RadonMeasureUP
  RadonBorelRegularity RadonFiniteInnerRegularity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FlatBoxRigidityNull.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation FullX := (fun _ : X => True).
Local Notation FullY := (fun _ : Y => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation hFullY := (fun (y : Y) (_ : True) =>
  @norm_full_domain_interior R Y NY y).
Local Notation UT := (current_domain R n FullX).
Local Notation C := (@current_space R h2 n FullX hFullX m).
Local Notation spt := (@current_support R h2 n FullX hFullX m).
Local Notation H := (@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R n)) m).

Variable T : C.
Hypothesis hFlat : @is_flat_current R h2 n m FullX hFullX T.
Hypothesis hT : @is_integration_representable_current R h2 n m FullX hFullX T.
Hypothesis hNull : H (spt T) = 0%E.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m FullX hFullX T hT).
Variable E : set X.
Hypothesis hE : @is_affine_subspace_dim R X m E.

(** Source for [flat_box_plane_compact_restriction_zero]: for
    every compact K in the plane E, the restriction of T to K is
    zero, Federer 4.2.3, p. 399, by 4.1.17, 4.1.15 and 4.1.18. *)
Lemma flat_box_plane_compact_restriction_zero (K : set UT) (hK : compact K)
    (hKM : measure_measurable mu K) :
  (forall z, K z -> E (set_val z)) ->
  @current_measurable_restriction R h2 n m FullX hFullX T hT K hKM = 0.
Proof.
move=> hKE.
pose S := @current_measurable_restriction R h2 n m FullX hFullX T hT K hKM.
have hSFlat : @is_flat_current R h2 n m FullX hFullX S.
  exact: (@current_flat_compact_measurable_restriction R h2 n m FullX hFullX
    T hT K hK hKM hFlat).
have hSE : spt S `<=` E.
  move=> x hx.
  have [z hz <-] := @current_compact_measurable_restriction_support
    R h2 n m FullX hFullX T hT K hK hKM x hx.
  exact: hKE z hz.
have hST : spt S `<=` spt T.
  exact: (@current_measurable_restriction_support_subset R h2 n m FullX hFullX
    T hT K hKM).
have [f [g [hF [hG [hCancel hRange]]]]] :=
  @affine_plane_lipschitz_section_exists R n m E hE.
pose hFImage := fun (y : Y) (_ : FullY y) => Logic.I.
pose hGImage := fun (x : X) (_ : FullX x) => Logic.I.
pose hIdImage := fun (x : X) (_ : FullX x) => Logic.I.
pose hFClass := @euclidean_affine_map_smooth R m n FullY hFullY f hF.
pose hGClass := @euclidean_affine_map_smooth R n m FullX hFullX g hG.
pose hFOne := (@norm_class_firstP R Y X NY NX hNY hNX FullY f).1 (hFClass 1%N).
pose hGOne := (@norm_class_firstP R X Y NX NY hNX hNY FullX g).1 (hGClass 1%N).
pose hFLocal := @norm_class_one_locally_metric_lipschitz R Y X NY NX hNY hNX
  FullY f hFOne.
pose hGLocal := @norm_class_one_locally_metric_lipschitz R X Y NX NY hNX hNY
  FullX g hGOne.
pose hIdLocal := @norm_class_one_locally_metric_lipschitz R X X NX NX hNX hNX
  FullX (fun x => x) ((@norm_class_firstP R X X NX NX hNX hNX FullX
    (fun x => x)).1 (@euclidean_affine_map_smooth R n n FullX hFullX
      (fun x => x) (linear_affine_map idfun) 1%N)).
pose hFGLocal := @metric_local_lipschitz_composition R XT YT XT FullX FullY
  g f hGImage hGLocal hFLocal.
pose Q := @CurrentFlatLipschitzPushforward.value R h2 n m m FullX FullY
  hFullX hFullY g hGImage hGLocal S hSFlat.
have hQFlat := proj1 (@CurrentFlatLipschitzPushforward.laws R h2 n m m
  FullX FullY hFullX hFullY g hGImage hGLocal S hSFlat).
have hQNull : @euclidean_lebesgue_measure R m
    (@current_support R h2 m FullY hFullY m Q) = 0%E.
  have hImageNull : @hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R m)) m (g @` spt T) = 0%E.
    exact: (@class_one_domain_hausdorff_null_image R n m m FullX (spt T) g
      hGOne (fun x _ => Logic.I) hNull).
  apply: (@measure_null_subset R _ (@euclidean_lebesgue_measure R m)
    (euclidean_lebesgue_is_measure R m) _ (g @` spt T)).
    move=> y hy.
    have [x hx <-] := @current_flat_lipschitz_pushforward_support R h2 n m m
      FullX FullY hFullX hFullY g hGImage hGLocal S hSFlat y hy.
    by exists x; first exact: hST.
  apply/eqP; rewrite eq_le (measure_nonnegative
    (euclidean_lebesgue_is_measure R m)) andbT -hImageNull.
  exact: euclidean_lebesgue_hausdorff_bound.
have hQZero : Q = 0 := current_top_flat_null_support hQFlat hQNull.
have hZeroImage : forall (Z : @current_space R h2 m FullY hFullY m)
    (hZ : @is_flat_current R h2 m m FullY hFullY Z), Z = 0 ->
    @CurrentFlatLipschitzPushforward.value R h2 m n m FullY FullX
      hFullY hFullX f hFImage hFLocal Z hZ = 0.
  move=> Z hZ hZ0; subst Z.
  exact: current_flat_lipschitz_pushforward_zero.
have hIdentity := @current_flat_lipschitz_identity_pushforward R h2 n m
  FullX hFullX hIdImage hIdLocal S hSFlat.
have hComp := @current_flat_lipschitz_pushforward_composition R h2 n m n m
  FullX FullY FullX hFullX hFullY hFullX g f hGImage hFImage hGLocal hFLocal
  S hSFlat.
have hAgree := @current_flat_lipschitz_support_agreement R h2 n n m
  FullX FullX hFullX hFullX (fun x => x) (fun x => f (g x)) hIdImage
  (fun x hx => hFImage (g x) (hGImage x hx)) hIdLocal hFGLocal S hSFlat.
change (S = 0); rewrite -hIdentity hAgree; last first.
  move=> x hx; have [y hy] := (hRange x).2 (hSE x hx).
  by rewrite -hy hCancel.
rewrite hComp; exact: hZeroImage hQZero.
Qed.

Hypothesis hMass : (@CurrentMass.value R h2 n m FullX hFullX T < +oo)%E.

(** Source for [flat_box_plane_variation_null]: ||T||(E)=0 for
    the m dimensional affine subspace E, Federer 4.2.3, p. 399. *)
Lemma flat_box_plane_variation_null : mu [set z : UT | E (set_val z)] = 0%E.
Proof.
pose hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m FullX hFullX T hT).
pose hm := distribution_representation_measure hBase.
pose hr := distribution_representation_radon hBase.
have hAM := @affine_plane_current_restriction_measurable R h2 n m m
  FullX hFullX T hT E hE.
have hTotal : (mu setT < +oo)%E.
  by rewrite -(@current_represented_mass_total R h2 n m FullX hFullX T hT).
have hAFinite : (mu [set z : UT | E (set_val z)] < +oo)%E.
  exact: le_lt_trans (@measure_mono R UT mu hm _ setT (subsetT _)) hTotal.
apply/eqP; rewrite eq_le (measure_nonnegative hm) andbT.
apply: (@radon_finite_measurable_inner_least R UT mu hm hr _ 0%E hAM hAFinite).
move=> K hK hKA.
pose hKM := @radon_compact_measurable R UT mu hm hr K hK.
have hMassK := @current_measurable_restriction_mass R h2 n m FullX hFullX
  T hT K hKM.
rewrite (flat_box_plane_compact_restriction_zero hK hKM hKA)
  current_mass_zero in hMassK.
by rewrite -hMassK.
Qed.
End FlatBoxRigidityNull.

(** Source for [federer_4_2_3_1]: if X in F_m(R^n), M(X)<oo,
    H^m(spt X)=0 and spt X is contained in the union of a
    finite family E_1,...,E_k of m dimensional affine subspaces
    of R^n, then X=0. Federer 4.2.3, p. 399, first proposition;
    the original hypotheses are retained (k=0 is allowed). *)
Theorem federer_4_2_3_1 (R : realType) (h2 : (1+1:R)!=0) n m k
    (E : 'I_k -> set (R_n R n))
    (hE : forall i, @is_affine_subspace_dim R (R_n R n) m (E i))
    (X : @current_space R h2 n (fun _ => True)
      (fun x _ => @norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) m)
    (hFlat : @is_flat_current R h2 n m _ _ X)
    (hMass : (@CurrentMass.value R h2 n m _ _ X < +oo)%E)
    (hNull : @hausdorff_measure R
      (inner_metric_space (@euclidean_inner_productP R n)) m
      (@current_support R h2 n _ _ m X) = 0%E)
    (hSupport : @current_support R h2 n _ _ m X `<=` \bigcup_i E i) :
  X = 0.
Proof.
pose hT := @current_finite_mass_representation R h2 n m _ _ X hMass.
pose gamma := @CurrentOpenAmbientVariation.value R h2 n m _ _ X hT.
have hGamma := @current_open_ambient_variation_measure R h2 n m _ _ X hT.
have hLaws := @CurrentOpenAmbientVariation.laws R h2 n m _ _ X hT.
have hPlanes : (gamma (\bigcup_i E i) = 0)%E.
  apply/eqP; rewrite eq_le (measure_nonnegative hGamma) andbT.
  apply: le_trans (measure_finite_union_bound E hGamma) _.
  rewrite big1 ?lexx // => i _.
  rewrite hLaws.
  exact: (@flat_box_plane_variation_null R h2 n m X hFlat hT hNull (E i) (hE i)
    hMass).
have hOutside := @current_open_ambient_variation_carried R h2 n m _ _ X hT.
apply: current_mass_zero_implies_zero.
rewrite -(@current_open_ambient_variation_total R h2 n m _ _ X hT).
apply: (measure_null_subset hGamma _
  (measure_null_union hGamma hPlanes hOutside)).
move=> x _; case: (pselect (@current_support R h2 n _ _ m X x))=> hx.
- by left; exact: hSupport.
- by right.
Qed.
