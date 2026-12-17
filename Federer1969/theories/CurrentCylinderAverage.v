(** Federer (1969), 4.3.15, p. 455. The time product of
    an arbitrary current carried in a height strip gives the
    translation-invariant current with the printed integral action. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate
  EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanCartesianMap EuclideanAdditiveGroup
  EuclideanLebesgueDimensions EuclideanLebesgueTranslation InnerMetric
  CurrentSpaces CurrentEvaluation CurrentDirac CurrentCartesianDomain CurrentCartesianPointInclusion
  CurrentCartesianPointInclusionProper CurrentCartesianPointProduct
  CurrentCartesianProductSealed CurrentCartesianProductAction CurrentCartesianSupportUpper
  CurrentHomotopyUP CurrentTranslationHomotopy CurrentTranslations
  CurrentProperSupport CurrentProperSupportMapAgreement CurrentCompositeProperness
  CurrentPushforwardUP CurrentPushforwardSealed CurrentPushforwardCompositionParameters
  CurrentPushforwardCongruence CurrentPushforwardMapAgreement
  CurrentOrientedCylinder CurrentCylinderMaps CurrentCylinderProper CurrentCylinderProductFubini
  SmoothTestEvaluation SmoothFormPullbackComposition
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasureBijectionIntegralTransport CovariantMeasureImage
  PartialFunctionPrecomposition SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentCylinderAverage.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hN d)).
Local Notation U d := (fun _ : X d => True).
Local Notation hU d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (N d) x).
Local Notation Z := (X n.+1).
Local Notation AB := (@euclidean_cartesian_set R 1 n (U 1) (U n)).
Local Notation hAB := (@current_cartesian_domain_open R 1 n (U 1) (U n)
  (hU 1) (hU n)).
Local Notation C d := (@current_space R h2 d (U d) (hU d) j).
Local Notation DT := (@current_test_space R h2 n (U n) (hU n) j).
Local Notation hE := (@current_smooth_space_laws R h2 n (U n) (hU n) j).
Local Notation atX := (@current_value R h2 n (U n) (hU n) j).
Local Notation spt := (@current_support R h2 n (U n) (hU n) j).
Local Notation sptP := (@current_support R h2 n.+1 AB hAB j).
Local Notation q := (@euclidean_last_block_map R 1 n).
Local Notation tcoord := (@euclidean_one_project R).
Local Notation Prod := (@CartesianCurrentProduct.value R h2 1 n 0 j
  (U 1) (U n) (hU 1) (hU n)).
Local Notation delta z := (@dirac_current R h2 1 (U 1) (hU 1) z).
Local Notation LebC := (@current_cylinder_time_measure R h2).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation LebT := (inner_metric_space (@euclidean_inner_productP R 1)).
Variable u : X n.
Local Notation f := (@current_cylinder_height R n u).
Local Notation H := (@current_translation_homotopy R n u).
Local Notation hHImage := (fun (z : Z) (_ : AB z) => Logic.I).
Local Notation hHClass := (@current_translation_homotopy_laws R n u).2.
Local Notation tau a := (@euclidean_translation R n (a*:u)).
Local Notation PushTau a := (@current_translation_pushforward R h2 n j (a*:u)).
Local Notation TestTau a := (@current_translation_test R h2 n j (a*:u)).
Local Notation Push P0 proper := (@CurrentPushforward.value R h2 n.+1 n j
  AB (U n) hAB (hU n) P0 H hHImage hHClass proper).

(** Source for [current_cylinder_height_bounded]: the support
    hypothesis f(spt S) bounded in Federer 4.3.15, p. 455. *)
Definition current_cylinder_height_bounded (S : C n) : Prop :=
  exists b : R, forall x, spt S x -> `|f x| <= b.

Hypothesis hu : N n u = 1.

Local Lemma cylinder_product_height_bound
    (A : @current_space R h2 1 (U 1) (hU 1) 0) S b :
  (forall x, spt S x -> `|f x| <= b) ->
  forall z, sptP (Prod A S) z -> `|f (q z)| <= b.
Proof.
move=> hB z hz; apply: hB.
exact: (@current_cartesian_support_upper R h2 1 n 0 j
  (U 1) (U n) (hU 1) (hU n) A S z hz).2.
Qed.

(** Source for [current_cylinder_average_proper]: the whole
    time product in Federer 4.3.15, p. 455, has support in
    a strip by the support law of 4.1.8, p. 360. *)
Lemma current_cylinder_average_proper (S : C n) :
  current_cylinder_height_bounded S ->
  @is_current_proper_on_support R h2 n.+1 n j AB hAB (U n)
    (Prod LebC S) H hHImage.
Proof.
move=> [b hB].
exact: (@current_cylinder_addition_proper R h2 n u hu j b (Prod LebC S)
  (@cylinder_product_height_bound LebC S b hB)).
Qed.

(** Source for [current_cylinder_average]: the original
    h#(L^1 times S) of Federer 4.3.15, p. 455. *)
Definition current_cylinder_average (S : C n) (hS : current_cylinder_height_bounded S) :=
  Push (Prod LebC S) (current_cylinder_average_proper hS).

Local Notation I z := (@current_cartesian_point_inclusion R 1 n z).
Local Notation hI z := (fun x hx => @current_cartesian_point_inclusion_image R 1 n
  (U 1) (U n) z Logic.I x hx).
Local Notation hIClass z := (@current_cartesian_point_inclusion_smooth R 1 n (U n) (hU n) z).
Local Notation Through z := (fun x => H (I z x)).
Local Notation hThrough z := (@current_smooth_composite_image R n n.+1 n
  (U n) AB (U n) (I z) H (hI z) hHImage).
Local Notation hThroughClass z := (@current_smooth_composite_class R n n.+1 n
  (U n) AB (I z) H (hI z) (hIClass z) hHClass).

Local Lemma cylinder_point_product_translate z (S : C n)
    (hp : @is_current_proper_on_support R h2 n.+1 n j AB hAB (U n)
      (Prod (delta z) S) H hHImage) :
  Push (Prod (delta z) S) hp = PushTau (tcoord z) S.
Proof.
have hEq x (_ : U n x) : Through z x = tau (tcoord z) x.
  rewrite current_translation_homotopy_coordinates.
  change ((@euclidean_block_split R 1 n (euclidean_block_join (z,x))).2+
    (tcoord (@euclidean_block_split R 1 n (euclidean_block_join (z,x))).1)*:u =
    tcoord z*:u+x).
  by rewrite euclidean_block_joinK addrC.
pose hpI := @current_cartesian_point_inclusion_proper R h2 1 n j
  (U 1) (U n) (hU 1) (hU n) z Logic.I S.
pose PS := @current_cartesian_point_pushforward R h2 1 n j
  (U 1) (U n) (hU 1) (hU n) z Logic.I S.
have hPS : Prod (delta z) S = PS :=
  @current_cartesian_point_product R h2 1 n j (U 1) (U n) (hU 1) (hU n) z Logic.I S.
have hpPS : @is_current_proper_on_support R h2 n.+1 n j AB hAB (U n) PS H hHImage
  by rewrite -hPS.
pose hTauP := @current_translation_proper R h2 n j (tcoord z*:u) S.
have hpComp := @current_proper_support_map_agreement R h2 n n j (U n) (U n)
  (hU n) S (tau (tcoord z)) (Through z) (fun _ _ => Logic.I) (hThrough z)
  (fun x hx => esym (hEq x hx)) hTauP.
have hComp := @current_pushforward_composition_parameters R h2 n n.+1 n j
  (U n) AB (U n) (hU n) hAB (hU n) (I z) H (hI z) hHImage
  (hIClass z) hHClass S hpComp hpI hpPS.
have hTau := @current_pushforward_map_agreement R h2 n n j
  (U n) (U n) (hU n) (hU n) (Through z) (tau (tcoord z))
  (hThrough z) (fun _ _ => Logic.I) (hThroughClass z)
  (@current_translation_smooth R n (tcoord z*:u)) S hpComp hTauP hEq.
have hP := @current_pushforward_current_congruence R h2 n.+1 n j
  AB (U n) hAB (hU n) H hHImage hHClass _ _ hp hpPS hPS.
exact: etrans hP (etrans (esym hComp) hTau).
Qed.

(** Source for [current_cylinder_average_action]: the equality
    h#(L^1 times S) = integral tau_(tu)#S dt in Federer
    4.3.15, p. 455. Use the point product of 4.1.8,
    p. 362, and the proper image composition of 4.1.7, p. 359. *)
Theorem current_cylinder_average_action (S : C n)
    (hS : current_cylinder_height_bounded S) (phi : DT) :
  is_measure_integral Leb (real_total_integrand
    (fun z : X 1 => atX (PushTau (tcoord z) S) phi))
    (atX (current_cylinder_average hS) phi)%:E.
Proof.
have [b hB] := hS.
have [psi [W [hW [hCW [hWA hAgree]]]]] :=
  @current_cylinder_addition_strip_test R h2 n u hu j b phi.
have hTest A : @is_current_pullback_test_replacement R h2 n.+1 n j
    AB (U n) hAB (hU n) (Prod A S) H hHImage hHClass phi psi.
  exists W; split=> //; split; last by split.
  move=> z hz; apply: hCW.
  exact: (@cylinder_product_height_bound A S b hB z hz).
have hAct := @CurrentPushforward.laws R h2 n.+1 n j
  AB (U n) hAB (hU n) (Prod LebC S) H hHImage hHClass
  (current_cylinder_average_proper hS) phi psi (hTest LebC).
have hI := @current_cylinder_product_time_integral R h2 n j S psi.
have hPair z : atX S (@current_cylinder_parameter_test R h2 n j z psi) =
    atX (PushTau (tcoord z) S) phi.
  pose hp := @current_cylinder_addition_proper R h2 n u hu j b (Prod (delta z) S)
    (@cylinder_product_height_bound (delta z) S b hB).
  have hEval := @CurrentPushforward.laws R h2 n.+1 n j AB (U n) hAB (hU n)
    (Prod (delta z) S) H hHImage hHClass hp phi psi (hTest (delta z)).
  rewrite /current_cylinder_parameter_test -(@current_cartesian_product_action R h2 1 n
    0 j (U 1) (U n) (hU 1) (hU n) (delta z) S psi).
  by rewrite -hEval cylinder_point_product_translate.
rewrite /current_cylinder_average hAct.
by rewrite (funext hPair) in hI.
Qed.

(** Source for [federer_4_3_15_average]: the first construction
    in Federer 4.3.15, p. 455, is translation invariant because
    the time coordinate is integrated with the translation invariant
    L^1 of 2.7.16, pp. 134–135, and 2.4.18, p. 90. *)
Theorem federer_4_3_15_average (S : C n) (hS : current_cylinder_height_bounded S) :
  @is_oriented_current_cylinder R h2 n j u (current_cylinder_average hS).
Proof.
split=> // a; apply: (@current_values_extensional R h2 n j (U n) (hU n))=> phi.
rewrite current_translation_pushforward_action.
pose k z := atX (PushTau (tcoord z) S) phi.
pose v := @euclidean_one_embed R a.
pose shift := @euclidean_translation R 1 v.
have h0 := current_cylinder_average_action hS phi.
have h1 := current_cylinder_average_action hS (TestTau a phi).
have hShift := (@measure_bijection_integral_iff R LebT LebT Leb Leb
  (euclidean_lebesgue_is_measure R 1) shift (@euclidean_translation R 1 (-v))
  (@euclidean_lebesgue_translation_bijection R 1 v)
  (real_total_integrand k) (atX (current_cylinder_average hS) phi)%:E).2 h0.
have hK : is_measure_integral Leb (real_total_integrand (fun z => k (shift z)))
    (atX (current_cylinder_average hS) phi)%:E.
  apply: (measure_integral_graph_equivalent _ hShift)=> z b.
  exact: (@precompose_total_integrand_graph R (X 1) (X 1) shift k z b).
have he z : atX (PushTau (tcoord z) S) (TestTau a phi) = k (shift z).
  have hTest : TestTau (tcoord z) (TestTau a phi) = TestTau (tcoord (shift z)) phi.
    apply: (smooth_test_values_extensional hE)=> x _.
    change (@current_test_value R h2 n (U n) (hU n) j (TestTau (tcoord z) (TestTau a phi)) x =
      @current_test_value R h2 n (U n) (hU n) j (TestTau (tcoord (shift z)) phi) x).
    rewrite !current_translation_test_values /shift /euclidean_translation.
    have hcoord : tcoord (v+z) = a+tcoord z.
      by rewrite /euclidean_one_project /v /euclidean_one_embed !ffunE.
    by rewrite hcoord scalerDl addrA.
  rewrite /k !current_translation_pushforward_action.
  by rewrite hTest.
rewrite (funext he) in h1.
exact: EFin_inj (measure_integral_unique h1 hK).
Qed.
End CurrentCylinderAverage.

(** Ordinary signed Lebesgue integral under the time change in
    Federer 4.3.15, p. 455, by 2.4.18, p. 90, and the translation
    invariance of L^1 in 2.7.16, pp. 134–135. *)
Lemma current_cylinder_time_integral_shift (R : realType)
    (a : R_n R 1) (k : R_n R 1 -> R) (c : \bar R) :
  is_measure_integral (@euclidean_lebesgue_measure R 1)
    (real_total_integrand k) c ->
  is_measure_integral (@euclidean_lebesgue_measure R 1)
    (real_total_integrand (fun z => k (a+z))) c.
Proof.
move=> h.
have hShift := (@measure_bijection_integral_iff R
  (inner_metric_space (@euclidean_inner_productP R 1))
  (inner_metric_space (@euclidean_inner_productP R 1))
  (@euclidean_lebesgue_measure R 1) (@euclidean_lebesgue_measure R 1)
  (euclidean_lebesgue_is_measure R 1) (@euclidean_translation R 1 a)
  (@euclidean_translation R 1 (-a))
  (@euclidean_lebesgue_translation_bijection R 1 a)
  (real_total_integrand k) c).2 h.
apply: (measure_integral_graph_equivalent _ hShift)=> z b.
exact: (@precompose_total_integrand_graph R (R_n R 1) (R_n R 1)
  (@euclidean_translation R 1 a) k z b).
Qed.
