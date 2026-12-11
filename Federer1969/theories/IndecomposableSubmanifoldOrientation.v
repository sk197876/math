(** Federer (1969), 4.2.25, p. 421, assertion (e): properties of
    the current T = (H^m restricted to B) wedge zeta of 4.1.31,
    p. 389, in R^n, used in the proof of (e):

    - B c spt T (4.1.31, p. 390, "H^m(A) > 0 for every nonempty
      relatively open subset A"), by the coefficient comparison of
      4.1.31, pp. 390-391;
    - ||T|| vanishes on every set which does not meet B, because
      ||gamma wedge xi|| = gamma wedge ||xi|| (4.1.7, p. 358);
    - spt T c Clos B;
    - if spt(S - k T) c R^n ~ B, then |k| M(T) <= M(S), because
      ||T||(R^n ~ W) = 0 for the open set W = R^n ~ spt(S - k T)
      containing B. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentCoefficientNorms
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMassSealed CurrentMassBasic
  CurrentMassFiniteAlgebra CurrentMassRepresentation
  CurrentFiniteMassRepresentation CurrentFiniteMassHomogeneity
  CurrentMassZeroDetection CurrentOpenRestriction
  CurrentOpenRestrictionSupport CurrentOpenRestrictionMass
  CurrentSupportExtensionality CurrentWholeSupportClosed
  CurrentVariationSubadditive CurrentRepresentedDensityVariation MeasureUP
  MeasureBasic MeasureDensity MeasureDensityNullSets MeasureRestriction
  OpenSubspaceMeasure RadonMeasureUP DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP HausdorffMeasure
  EuclideanSubmanifoldUP SubmanifoldOpenRestriction SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationOpenRestriction
  SubmanifoldOrientationCurrentOpenRestriction SubmanifoldOrientationMeasure
  SubmanifoldOrientationCurrentRepresentation
  SubmanifoldSignedCoefficientUniqueness IndecomposableSubmanifoldPart.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IndecomposableSubmanifoldOrientation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation spt p := (@current_support R h2 n Full hFull p).
Local Notation rep p T :=
  (@is_integration_representable_current R h2 n p Full hFull T).
Local Notation mu p T hT :=
  (@NormalisedCurrent.measure R h2 n p Full hFull T hT).
Local Notation VT :=
  (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Local Notation H := (@hausdorff_measure R XT m).
Variable B : set X.
Local Notation BT := [the topologicalType of set_type (B : set XT)].
Variable zeta : BT -> VT.
Hypothesis hB : @is_euclidean_submanifold R n m 1 B.
Hypothesis hZeta : @is_submanifold_orienting_field R h2 n m B zeta.
Hypothesis hFinite :
  forall K : set XT, compact K -> K `<=` Full -> (H (B `&` K) < +oo)%E.
Variable T : C m.
Hypothesis hT :
  @is_submanifold_orientation_current R h2 n m Full hFull B zeta T.

(** Source for [submanifold_orientation_variation_null]: Federer
    4.1.7, p. 358, "||gamma wedge xi|| = gamma wedge ||xi||", for
    T = (H^m restricted to B) wedge zeta of 4.1.31, p. 389: ||T||(A)
    = 0 whenever A does not meet B.  Supporting lemma for 4.2.25(e),
    p. 421. *)
Lemma submanifold_orientation_variation_null (hTr : rep m T) (A : set UT) :
  (forall z, A z -> ~ B (set_val z)) -> mu m T hTr A = 0%E.
Proof.
move=> hA.
have [g [_ [_ [_ [hField hRep]]]]] :=
  @submanifold_orientation_current_representation R h2 n m Full hFull B zeta
    (fun _ _ => I) hB hFinite hZeta T hT.
have [hTau hRadon] :=
  @submanifold_orientation_measure_radon R n m Full hFull B hB hFinite.
rewrite (@current_represented_original_variation R h2 n m Full hFull _ hTau
  hRadon _ hField T hRep hTr).
apply: (measure_density_null_set hTau (measure_with_density_laws _ _)).
rewrite /open_subspace_measure /measure_restrict.
have -> : B `&` (set_val @` A) = set0.
  apply/seteqP; split=> [x [hx [z hz hzx]]|//].
  by apply: (hA z hz); rewrite hzx.
have hH := @hausdorff_measure_is_measure R XT m; exact (measure_empty hH).
Qed.

(** Source for [submanifold_orientation_support_contains]: Federer
    4.1.31, p. 390, "H^m(A) > 0 for every nonempty relatively open
    subset A", in the form B c spt T: if b in B ~ spt T, then the
    restriction of T to V = R^n ~ spt T is the zero current and also
    the current (H^m restricted to B cap V) wedge zeta, contrary to
    the coefficient comparison of 4.1.31, pp. 390-391.  Supporting
    lemma for 4.2.25(e), p. 421. *)
Lemma submanifold_orientation_support_contains : B `<=` spt m T.
Proof.
move=> b hb; apply/not_notP=> hbT.
pose V := ~` spt m T.
have hV : @open XT V.
  exact/closed_openC/(@current_whole_support_closed R h2 n m hFull).
pose hVi := submanifold_part_open_interior hV.
have hVU : V `<=` Full by [].
have hT' := @submanifold_orientation_current_open_restriction R h2 n m
  Full V hFull hVi hVU B zeta hB hZeta T hT.
have h0 : @current_open_restriction R h2 n m V Full hVi hFull hVU T = 0.
  apply/(@current_empty_support_iff_zero R h2 n m V hVi).
  rewrite (@current_open_restriction_support R h2 n m V Full hVi hFull hVU T).
  by move=> x [hx hxT].
have hBV := @euclidean_submanifold_open_restriction R n m 1 B V hB hV.
have hZV := @submanifold_orientation_restriction_laws R h2 n m B V zeta hV
  hZeta.
have hFV : forall K : set XT, compact K -> K `<=` V ->
    (H ((B `&` V) `&` K) < +oo)%E.
  move=> K hK hKV; apply: le_lt_trans (hFinite hK (fun _ _ => I)).
  have hH := @hausdorff_measure_is_measure R XT m.
  refine (measure_mono hH _).
  by move=> x [[hx _] hxK].
have hne : (B `&` V) !=set0 by exists b.
have := @submanifold_orientation_signed_coefficient_unique R h2 n m
  (ltn0Sn j) V hVi (B `&` V) _ _ (fun x hx => hx.2) hBV hFV hZV hZV _ _ hT'
  hT' 0 1 (lexx 0).
rewrite h0 !scaler0 normr1=> /(_ erefl hne) /eqP.
by rewrite eq_sym oner_eq0.
Qed.

(** Source for [submanifold_orientation_support_closure]: Federer
    4.1.31, p. 389, spt[(H^m restricted to B) wedge zeta] c Clos B,
    because ||T|| vanishes on every open set which does not meet B
    (4.1.7, p. 358).  Supporting lemma for 4.2.25(e), p. 421. *)
Lemma submanifold_orientation_support_closure (hTr : rep m T) :
  spt m T `<=` @closure XT B.
Proof.
move=> x hxT N hN; apply/not_notP=> hNB.
pose V := @interior XT N.
have hV : @open XT V := @open_interior XT N.
have hVx : V x := hN.
have hVB : forall y, V y -> ~ B y.
  move=> y hy hBy; apply: hNB; exists y; split=> //.
  exact: (@interior_subset XT N y hy).
have h0 := @submanifold_orientation_variation_null hTr
  [set z : UT | V (set_val z)] (fun z hz => hVB _ hz).
pose hVi := submanifold_part_open_interior hV.
have hR0 : @current_open_restriction R h2 n m V Full hVi hFull
    (fun _ _ => I) T = 0.
  apply: current_mass_zero_implies_zero.
  by rewrite (@current_variation_open_restriction_mass R h2 n m Full hFull V
    hVi (fun _ _ => I) T hTr).
have hE0 := (@current_empty_support_iff_zero R h2 n m V hVi _).2 hR0.
rewrite (@current_open_restriction_support R h2 n m V Full hVi hFull
  (fun _ _ => I) T) in hE0.
exact: hE0 x (conj hVx hxT).
Qed.

(** Source for [submanifold_orientation_mass_lower]: Federer 4.1.7,
    p. 358, "M(T) = ||T||(U)", for T = (H^m restricted to B) wedge
    zeta: if spt(S - k T) c R^n ~ B, then |k| M(T) <= M(S).  With
    W = R^n ~ spt(S - k T), the restrictions of S and k T to W agree,
    and ||T||(R^n ~ W) = 0 because R^n ~ W does not meet B.
    Supporting lemma for 4.2.25(e), p. 421. *)
Lemma submanifold_orientation_mass_lower (hTf : (M m T < +oo)%E)
    (S : C m) (k : R) :
  spt m (S - k *: T) `<=` ~` B -> (`|k|%:E * M m T <= M m S)%E.
Proof.
move=> hSk.
have hTr := @current_finite_mass_representation R h2 n m Full hFull T hTf.
pose W := ~` spt m (S - k *: T).
have hW : @open XT W.
  exact/closed_openC/(@current_whole_support_closed R h2 n m hFull).
pose hWi := submanifold_part_open_interior hW.
have hWU : W `<=` Full by [].
pose r := @current_open_restriction R h2 n m W Full hWi hFull hWU.
have hr0 : r (S - k *: T) = 0.
  apply/(@current_empty_support_iff_zero R h2 n m W hWi).
  rewrite (@current_open_restriction_support R h2 n m W Full hWi hFull hWU).
  by move=> x [hx hxS].
have hlin : r (S - k *: T) = r S - k *: r T by rewrite linearB linearZ.
have hrS : r S = k *: r T.
  by apply/eqP; rewrite -subr_eq0 -hlin hr0.
have hrTf : (@CurrentMass.value R h2 n m W hWi (r T) < +oo)%E.
  apply: le_lt_trans hTf.
  exact: (@current_open_restriction_mass_bound R h2 n m W Full hWi hFull hWU
    T).
pose W' := [set z : UT | W (set_val z)].
have hW' : open W'.
  apply: open_comp=> [z _|]; last exact: hW.
  exact: initial_continuous.
have eTW := @current_variation_open_restriction_mass R h2 n m Full hFull W
  hWi hWU T hTr.
have eT := @current_represented_mass_total R h2 n m Full hFull T hTr.
have hrad := distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m Full hFull T hTr)).
rewrite (radon_open_measurable hrad hW') setTI in eT.
rewrite (@submanifold_orientation_variation_null hTr (setT `\` W')) ?adde0
  in eT; last first.
  move=> z [_ hz]; apply: hSk.
  by case: (pselect (spt m (S - k *: T) (set_val z)))=> // h; case: hz.
apply: le_trans (@current_open_restriction_mass_bound R h2 n m W Full hWi
  hFull hWU S).
rewrite -/r hrS (@current_finite_mass_homogeneous R h2 n m W hWi (r T) k hrTf).
by rewrite eTW -eT.
Qed.
End IndecomposableSubmanifoldOrientation.
