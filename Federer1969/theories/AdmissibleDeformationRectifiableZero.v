(** Federer (1969), 4.2.2, p. 398, supporting "If T is rectifiable, so
    are f_{#u}T and H_u(f,g)T": the restriction of a rectifiable current
    to an open set O.  First, for a representable current T = P + N with
    spt P contained in O and spt N disjoint from O, the restriction of T
    to O is P (4.1.7, pp. 356-357, and the support of 4.1.1, p. 344).
    Second, in dimension zero a rectifiable current is a finite integer
    combination of point masses (4.1.24, p. 381, and 4.1.29, p. 386);
    splitting the points according to their membership in O shows that
    its restriction to O is rectifiable.  Condition 4.1.28(5), used in
    positive dimension, assumes m > 0. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentMeasurableRestriction CurrentSlicesUP
  CurrentRestrictionAlmostSets CurrentRadonSupport
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureBasic MeasureFiniteClosure MeasureAlmostUP
  MeasureAlmostBasic FatouNullRestriction FunctionalSupportUP NormOpenTopology
  SmoothCompactSet CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentSupportExtensionality CurrentSupportAgreement CurrentDirac
  DiracCurrentBounds PolyhedralCurrentUnion IntegralCurrentClassesUP
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableZeroPolyhedral ZeroRectifiableCompactIndex.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section AdmissibleDeformationRestrictionSplit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation spt := (@current_support R h2 n U hU m).
Local Notation tspt := (@current_test_support R h2 n m U hU).
Local Notation action := (@current_value R h2 n U hU m).
Variable T : C.
Hypothesis hT : @is_integration_representable_current R h2 n m U hU T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m U hU T hT).
Variable O : set X.
Hypothesis hO : @open XT O.
Local Notation A := [set z : UT | O (set_val z)].
Hypothesis hA : measure_measurable mu A.
Local Notation S := (@current_measurable_restriction R h2 n m U hU T hT A hA).

(** Source for [current_measurable_restriction_open_split]: if
    T = P + N, spt P is contained in the open set O and spt N does not
    meet O, then T restricted to O equals P, by 4.1.7, pp. 356-357, and
    the support of 4.1.1, p. 344; supporting Federer 4.2.2, p. 398. *)
Lemma current_measurable_restriction_open_split (P N : C) :
  T = P + N -> spt P `<=` O -> (forall x, spt N x -> ~ O x) -> S = P.
Proof.
move=> hTPN hP hN.
pose hBase := normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU T hT).
have hm := distribution_representation_measure hBase.
pose B : set UT := [set z | O (set_val z) /\ spt T (set_val z)].
have hNull := current_radon_outside_support_null hT.
have hSpt : measure_measurable mu [set z : UT | spt T (set_val z)].
  exact: measure_conull_set_measurable hm _ hNull.
have hB : measure_measurable mu B.
  exact: (measure_measurable_intersection hm hA hSpt).
have hAB : S = @current_measurable_restriction R h2 n m U hU T hT B hB.
  apply: current_measurable_restriction_almost_sets.
  apply: (measure_almost_everywhere_mono hm _ hNull)=> z hz.
  by split=> [hzO|[]//]; split.
have hTsub : spt T `<=` spt P `|` spt N.
  by move=> x hx; apply: (@current_support_linear_union R h2 n m U hU 1 P N);
    rewrite scale1r -hTPN.
have hSub (F G : C) psi : action (F - G) psi = action F psi - action G psi.
  by rewrite raddfB hom_addE -[- action G]scaleN1r hom_scaleE scaleN1r.
apply/eqP; rewrite -subr_eq0; apply/eqP.
apply: (@current_empty_support_iff_zero R h2 n m U hU _).1=> x [hUx hNot].
apply: hNot.
case: (pselect (O x))=> hOx.
- exists O; split=> //; split=> // phi hPhi.
  rewrite hSub current_measurable_restriction_test_inside; last first.
    by move=> z hz; exact: hPhi _ hz.
  rewrite hTPN raddfD hom_addE addrAC subrr add0r.
  apply: current_test_disjoint_support_zero=> y hy hPhiy.
  exact: hN _ hy (hPhi _ hPhiy).
- have hPx : ~ spt P x by move=> /hP.
  have [W [[hWopen hWP] hWx]] := contrapT (fun hNo => hPx (conj hUx hNo)).
  exists W; split=> //; split=> // phi hPhi.
  rewrite hSub (hWP phi hPhi) subr0 hAB.
  apply: current_measurable_restriction_test_outside=> z hz [hzO hzT].
  case: (hTsub _ hzT)=> [hzP|hzN]; last exact: hN _ hzN hzO.
  apply: hzP.2; exists W; split; first by split.
  exact: hPhi _ hz.
Qed.
End AdmissibleDeformationRestrictionSplit.

Section AdmissibleDeformationRectifiableZero.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU 0%N).
Local Notation spt := (@current_support R h2 n U hU 0%N).
Local Notation point := (@dirac_current R h2 n U hU).
Local Notation psum K s := (@compact_integer_point_sum R h2 n U hU K s).

(** Source for [seq_in_filter_pred]: a member of a filtered sequence
    satisfies the filtering predicate; list background for the point
    sums of Federer 4.1.24, p. 381, used in 4.2.2, p. 398. *)
Lemma seq_in_filter_pred (T : Type) (a : pred T) (s : seq T) (p : T) :
  List.In p (seq.filter a s) -> a p.
Proof.
elim: s=> [|q s ih] //=; case hq: (a q)=> /=; last exact: ih.
by case=> [<-|/ih].
Qed.

(** Source for [compact_integer_point_sum_support]: the support of a
    finite integer combination of point masses lies in the set of its
    centres, 4.1.1, p. 344, and 4.1.24, p. 381; supporting Federer
    4.2.2, p. 398. *)
Lemma compact_integer_point_sum_support
    (K : smooth_compact_set hNX U) (s : seq (int * {x : X |
      smooth_compact_carrier K x})) (F : set X) :
  (forall p, List.In p s -> F (proj1_sig p.2)) ->
  spt (psum K s) `<=` F.
Proof.
elim: s=> [|p s ih] hs x.
  rewrite /compact_integer_point_sum big_nil.
  by move=> hx; have := (@current_empty_support_iff_zero R h2 n 0%N U hU 0).2
    (erefl _) x hx.
rewrite /compact_integer_point_sum big_cons=> /current_support_linear_union.
case=> [hx|hx].
- have hc : U (proj1_sig p.2).
    exact: smooth_compact_in_domain K _ (proj2_sig p.2).
  have := @dirac_current_support_subset R h2 n U hU _ hc x hx.
  by move=> ->; apply: hs; left.
- by apply: ih hx=> q hq; apply: hs; right.
Qed.

Variable T : C.
Hypothesis hT : @is_integration_representable_current R h2 n 0%N U hU T.
Local Notation mu := (@NormalisedCurrent.measure R h2 n 0%N U hU T hT).
Variable O : set X.
Hypothesis hO : @open XT O.
Local Notation A := [set z : UT | O (set_val z)].
Hypothesis hA : measure_measurable mu A.
Local Notation S := (@current_measurable_restriction R h2 n 0%N U hU T hT A hA).

(** Source for [rectifiable_current_zero_open_restriction]: in dimension
    zero, the restriction of a rectifiable current to an open set is
    rectifiable, by the point representation of 4.1.24, p. 381, and
    4.1.29, p. 386; used for "If T is rectifiable, so are f_{#u}T and
    H_u(f,g)T", Federer 4.2.2, p. 398. *)
Theorem rectifiable_current_zero_open_restriction :
  @is_rectifiable_current R h2 n U hU 0%N T ->
  @is_rectifiable_current R h2 n U hU 0%N S.
Proof.
move=> hRect.
have [K hK] := hRect.
have hPoly := (@rectifiable_zero_polyhedral_union_iff R h2 n U hU T).1 hRect.
have [s hs] := integral_polyhedral_zero_point_sum_in_support_index hPoly
  (rectifiable_current_support hK).
pose a := fun p : int * {x : X | smooth_compact_carrier K x} =>
  `[< O (proj1_sig p.2) >].
pose P := psum K (seq.filter a s).
pose N := psum K (seq.filter (predC a) s).
have hTPN : T = P + N.
  rewrite hs /P /N /compact_integer_point_sum !big_filter.
  exact: bigID.
have hP : spt P `<=` O.
  apply: compact_integer_point_sum_support=> p hp.
  exact/asboolP/(seq_in_filter_pred hp).
have hN : forall x, spt N x -> ~ O x.
  move=> x hx; have := @compact_integer_point_sum_support K
    (seq.filter (predC a) s) (~` O) _ x hx; apply.
  move=> p hp; have := seq_in_filter_pred hp.
  by rewrite /= => /asboolPn.
rewrite (current_measurable_restriction_open_split hO hA hTPN hP hN).
exists K.
apply: (@rectifiable_zero_polyhedral_iff R h2 n U hU K _).2.
exact: compact_integer_point_sum_polyhedral.
Qed.
End AdmissibleDeformationRectifiableZero.
